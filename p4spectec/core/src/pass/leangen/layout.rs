//! Which Lean file each block of declarations goes to
//!
//! Lean compiles a file at a time and forbids import cycles,
//! so the files must follow the dependencies of the blocks.
//! `homes` reads where each definition comes from,
//! and `place` assigns the blocks, given in dependency order, to files:
//!
//! ```text
//! types                      one file per specification module
//! a recursion of relations   a file of its own
//! everything else            one file per specification file
//! ```
//!
//! A block that would close a cycle between files opens the next file
//! of its home instead (`Typing`, `Typing_1`, …).

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::lang::al::ast::*;
use crate::pass::leanprep::util::graph;

use super::{
    Block, Layer,
    ast::{ModPath, Name, Seg, Term},
    print, table,
};

// == Homes

/// The directories and file stem of a source path, outermost first.
fn segments(path: &str) -> Vec<String> {
    let path = path.strip_suffix(".spectec").unwrap_or(path);
    path.split('/')
        .filter(|segment| !segment.is_empty() && *segment != ".")
        .map(String::from)
        .collect()
}

/// The printed name of a definition that the tables key it by.
fn text_of(def: &Def) -> Option<String> {
    match &def.node {
        DefKind::Typ(TypDef::Extern(typ)) => Some(table::key(&typ.qid)),
        DefKind::Typ(TypDef::Defined(typ)) => Some(table::key(&typ.qid)),
        DefKind::Rel(RelDef::Extern(rel)) => Some(table::key(&rel.qid)),
        DefKind::Rel(RelDef::Defined(rel)) => Some(table::key(&rel.qid)),
        DefKind::MetaFunc(MetaFuncDef::Extern(func)) => Some(table::key(&func.qid)),
        DefKind::MetaFunc(MetaFuncDef::Builtin(func)) => Some(table::key(&func.qid)),
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => Some(table::key(&func.qid)),
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => Some(table::key(&func.qid)),
        DefKind::Var(_) => None,
    }
}

/// The source file of every relation and function, as path segments.
///
/// The segments are relative to the directory all source files share.
/// A definition a pass generated takes the home of one that refers to it,
/// the first in path order among those nearest to a source definition.
pub fn homes(spec: &Spec) -> HashMap<String, Vec<String>> {
    let mut paths: HashMap<String, Vec<String>> = HashMap::new();
    let mut texts_generated = Vec::new();
    for module in spec {
        for def in &module.defs {
            let Some(text) = text_of(def) else { continue };
            let file = def.span.left.file.name();
            if file.is_empty() {
                texts_generated.push((text, module.modid.node.to_string()));
            } else {
                paths.insert(text, segments(file));
            }
        }
    }
    // Drop the directories every source file shares
    let count_shared = paths
        .values()
        .map(|path| path.len().saturating_sub(1))
        .min()
        .unwrap_or(0);
    let count_shared = (0..count_shared)
        .take_while(|idx| {
            let mut segments = paths.values().map(|path| &path[*idx]);
            let segment = segments.next();
            segments.all(|segment_other| Some(segment_other) == segment)
        })
        .count();
    let mut homes: HashMap<String, Vec<String>> = paths
        .into_iter()
        .map(|(text, path)| (text, path[count_shared..].to_vec()))
        .collect();
    // Give a generated definition the first home, in path order, of those that refer to it
    let callees = graph::callees(spec);
    let graph_refs = graph::graph(&callees);
    let texts_homeless: HashSet<&String> = texts_generated.iter().map(|(text, _)| text).collect();
    loop {
        // Decide a whole round from the homes before it, so the order of the graph is no matter
        let mut homes_found: HashMap<String, Vec<String>> = HashMap::new();
        for (text, refs) in &graph_refs {
            let Some(home) = homes.get(text) else { continue };
            for text_ref in refs {
                if !texts_homeless.contains(text_ref) || homes.contains_key(text_ref) {
                    continue;
                }
                match homes_found.get_mut(text_ref) {
                    Some(home_found) if *home_found <= *home => {}
                    Some(home_found) => *home_found = home.clone(),
                    None => {
                        homes_found.insert(text_ref.clone(), home.clone());
                    }
                }
            }
        }
        if homes_found.is_empty() {
            break;
        }
        homes.extend(homes_found);
    }
    // What nothing refers to stays with its module
    for (text, text_module) in texts_generated {
        homes.entry(text).or_insert_with(|| vec![text_module]);
    }
    homes
}

// == Files

/// The directory of a layer under the root module.
fn dir(layer: Layer) -> &'static str {
    match layer {
        Layer::Typ => "Typ",
        Layer::Host => "Host",
        Layer::Rel => "Rel",
        Layer::Sig => "Exec",
        Layer::Body => "Exec",
        Layer::Tie => "Exec",
    }
}

/// The file path for a home, with a suffix when the home has several files.
fn path(root: &ModPath, layer: Layer, home: &[String], suffix: &str) -> ModPath {
    let mut path = root.child(dir(layer));
    // The bodies sit apart from the signature and the handler
    if layer == Layer::Body {
        path = path.child("Body");
    }
    for (idx, segment) in home.iter().enumerate() {
        let mut lean = print::root(segment);
        if idx + 1 == home.len() {
            lean.push_str(suffix);
        }
        path = path.child(&lean);
    }
    path
}

/// The global names a block mentions, as their owners.
fn refs(block: &Block) -> HashSet<Vec<Seg>> {
    let mut owners = HashSet::new();
    for decl in &block.decls {
        decl.visit(&mut |term| {
            if let Term::Name(name) = term
                && name.is_global()
            {
                owners.insert(name.owner().to_vec());
            }
        });
    }
    owners
}

/// Tells whether file `from` imports file `to`, directly or through others.
fn reaches(deps: &[BTreeSet<usize>], from: usize, to: usize) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![from];
    while let Some(file) = todo.pop() {
        if file == to {
            return true;
        }
        if seen.insert(file) {
            todo.extend(deps[file].iter().copied());
        }
    }
    false
}

/// Assigns each block a file, keeping the imports free of cycles.
///
/// The blocks come in dependency order. Returns the file of each block.
pub fn place(blocks: &[Block], root: &ModPath) -> Vec<ModPath> {
    // Find the block that declares each name
    let mut owners: HashMap<Vec<Seg>, usize> = HashMap::new();
    for (idx, block) in blocks.iter().enumerate() {
        for decl in &block.decls {
            for name in decl.names() {
                owners.insert(name.owner().to_vec(), idx);
            }
        }
    }
    let mut paths: Vec<ModPath> = Vec::new();
    let mut deps: Vec<BTreeSet<usize>> = Vec::new();
    let mut files: Vec<usize> = Vec::with_capacity(blocks.len());
    // The open file of each home, and how many files the home has
    let mut chunks: HashMap<(Layer, Vec<String>), (usize, usize)> = HashMap::new();
    let mut paths_taken: HashSet<ModPath> = HashSet::new();
    for (idx, block) in blocks.iter().enumerate() {
        let files_dep: BTreeSet<usize> = refs(block)
            .iter()
            .filter_map(|owner| owners.get(owner).copied())
            .filter(|idx_dep| *idx_dep < idx)
            .map(|idx_dep| files[idx_dep])
            .collect();
        let mut open =
            |path_new: ModPath, paths: &mut Vec<ModPath>, deps: &mut Vec<BTreeSet<usize>>| {
                // Keep file paths apart whatever the names are
                let mut path_unique = path_new.clone();
                let mut count = 0;
                while !paths_taken.insert(path_unique.clone()) {
                    count += 1;
                    let mut segments = path_new.0.clone();
                    let segment = segments.pop().expect("a file path has a segment");
                    segments.push(format!("{segment}_x{count}").into());
                    path_unique = ModPath(segments);
                }
                paths.push(path_unique);
                deps.push(BTreeSet::new());
                paths.len() - 1
            };
        let file = if block.is_isolated() {
            // A recursion of relations compiles alone
            let name = block
                .records
                .first()
                .map(|record| print::name(&record.name));
            let suffix = format!("_{}", name.unwrap_or_default().replace('.', "_"));
            open(path(root, block.layer, &block.home, &suffix), &mut paths, &mut deps)
        } else {
            let key = (block.layer, block.home.clone());
            let chunk = chunks.get(&key).copied();
            // Stay in the open file unless a dependency already imports it
            let file_open = chunk.map(|(file, _)| file).filter(|file| {
                !files_dep
                    .iter()
                    .any(|file_dep| file_dep != file && reaches(&deps, *file_dep, *file))
            });
            match file_open {
                Some(file) => file,
                None => {
                    let count = chunk.map_or(0, |(_, count)| count);
                    let suffix = if count == 0 { String::new() } else { format!("_{count}") };
                    let file =
                        open(path(root, block.layer, &block.home, &suffix), &mut paths, &mut deps);
                    chunks.insert(key, (file, count + 1));
                    file
                }
            }
        };
        deps[file].extend(files_dep.into_iter().filter(|file_dep| *file_dep != file));
        files.push(file);
    }
    files.into_iter().map(|file| paths[file].clone()).collect()
}

/// Records the file of every global name in the blocks.
///
/// Returns the file of each declaration owner, for names declared elsewhere.
pub fn relocate(blocks: &mut [Block], paths: &[ModPath]) {
    let mut modules: HashMap<Vec<Seg>, ModPath> = HashMap::new();
    for (block, path) in blocks.iter().zip(paths) {
        for decl in &block.decls {
            for name in decl.names() {
                modules.insert(name.owner().to_vec(), path.clone());
            }
        }
    }
    let mut rewrite = |name: &mut Name| {
        if name.is_global()
            && let Some(module) = modules.get(name.owner())
        {
            name.module = module.clone();
        }
    };
    for block in blocks.iter_mut() {
        for decl in &mut block.decls {
            decl.names_mut(&mut rewrite);
        }
        for record in &mut block.records {
            rewrite(&mut record.name);
        }
    }
}
