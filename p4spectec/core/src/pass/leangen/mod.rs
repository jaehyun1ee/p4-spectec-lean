//! Lean 4 files for an AL specification prepared by the `leanprep` passes
//!
//! `generate` builds a Lean syntax tree (`ast`) and never text:
//! the types (`typdef`), the builtin and extern declarations,
//! and every `hint(prop)` definition as an inductive proposition (`prop`).
//! Declarations that refer to each other share a `mutual` block,
//! `layout` spreads the blocks over files, and `print` spells the result.
//!
//! A definition the generator cannot translate, or one listed in
//! `Options::axiomatized`, is declared by an `axiom` of the same type,
//! and every declaration is recorded in `Output::records`.

pub mod ast;
mod exec;
mod layout;
mod name;
mod order;
pub mod print;
mod prop;
pub mod support;
mod table;
mod typ;
mod typdef;

use std::collections::{HashMap, HashSet};

use crate::lang::{al::ast::*, sl};

use crate::pass::leanprep::{Analysis, hint, util::graph};

pub use prop::exp::Stats;

use ast::{Constant, Decl, DeclKind, Def, DefKeyword, ModPath, Seg, Term};
use table::Table;
use typ::{Res, TParams, Typs};

/// The number of `leanprep` rewriting passes the generator expects to have run.
pub const PASSES: usize = 3;

/// What to generate besides the specification itself.
#[derive(Clone, Debug)]
pub struct Options {
    /// The root module of the generated files.
    pub root: String,
    /// Lean names of relations and functions to declare as axioms.
    pub axiomatized: HashSet<String>,
    /// Whether premises that bind a variable to a pattern stay as premises.
    pub keeps_bindings: bool,
    /// Whether the inductive propositions are generated.
    pub emits_prop: bool,
    /// Whether the interaction trees are generated.
    pub emits_itree: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            root: String::from("Spec"),
            axiomatized: HashSet::new(),
            keeps_bindings: false,
            emits_prop: true,
            emits_itree: true,
        }
    }
}

/// The part of the output a block belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Layer {
    /// The types, shared by both targets.
    Typ,
    /// The builtin and extern declarations, shared by both targets.
    Host,
    /// The inductive propositions.
    Rel,
    /// The requests of the interaction trees.
    Sig,
    /// The bodies of the interaction trees.
    Body,
    /// The handler that ties the bodies together.
    Tie,
}

/// One Lean declaration of the output.
#[derive(Clone, Debug)]
pub struct Record {
    pub name: ast::Name,
    /// `syntax`, `relation`, `function`, `builtin`, `extern`, `prior`, or `success`.
    pub kind: &'static str,
    /// The specification name, `Mod#id`.
    pub source: String,
    /// The Lean keyword it is declared with, or `placeholder` for a stand-in.
    pub form: &'static str,
    /// Why it is a placeholder, when it is one.
    pub reason: String,
    /// The file that declares it.
    pub file: ModPath,
}

/// One declaration before it is grouped with those it recurs with.
pub struct Item {
    pub decl: Decl,
    /// The specification name whose source file the declaration goes with.
    pub home: String,
    pub record: Record,
}

/// Declarations that go to one file together, with what they came from.
pub struct Block {
    pub decls: Vec<Decl>,
    pub layer: Layer,
    /// The path segments of the source the block goes with.
    pub home: Vec<String>,
    /// Whether the block is a recursion of several declarations.
    pub is_recursive: bool,
    pub records: Vec<Record>,
}

impl Block {
    /// Tells whether the block gets a file of its own.
    pub fn is_isolated(&self) -> bool {
        self.is_recursive && self.layer == Layer::Rel
    }
}

/// The generated files with their declarations and counts.
pub struct Output {
    pub files: Vec<ast::File>,
    pub records: Vec<Record>,
    /// Definitions whose tree tries another alternative after a request, with counts.
    pub fallbacks: Vec<(String, usize)>,
    pub stats: Stats,
}

// == Host declarations

/// The type of a host function: type parameters, parameters, and the result.
fn typ_host(typs: &Typs<'_>, tparams: &[TParam], params: &[Param], typ_ret: &Typ) -> Res<Term> {
    let inline = HashSet::new();
    let mut names = name::Names::new(typs.table.roots.iter().cloned());
    let mut names_tparam = TParams::new();
    let mut binders = Vec::new();
    for tparam in tparams {
        let name = ast::Name::var(names.unique(ast::NameKind::Var, &tparam.node));
        binders.push(ast::Binder::explicit(name.clone(), Term::Sort(ast::Sort::Type)));
        names_tparam.insert(table::key(tparam), name);
    }
    let mut terms = Vec::new();
    for param in params {
        match &param.node {
            ParamKind::Exp(typ) => terms.push(typs.term(&names_tparam, &inline, &typ.node)?),
            ParamKind::Def(..) => return Err("a host function that takes a function".to_string()),
        }
    }
    let typ = Term::arrows(terms, typs.term(&names_tparam, &inline, &typ_ret.node)?);
    Ok(if binders.is_empty() { typ } else { Term::Forall(binders, Box::new(typ)) })
}

/// Declares a builtin or extern function as a Lean function.
///
/// A builtin the support files define takes that definition;
/// any other is `opaque` when Lean knows its result type is inhabited,
/// and an `axiom` otherwise.
fn host_func(
    typs: &Typs<'_>,
    name: &ast::Name,
    is_builtin: bool,
    qid: &QId,
    tparams: &[TParam],
    params: &[Param],
    typ_ret: &Typ,
) -> Res<(Decl, &'static str)> {
    let typ = typ_host(typs, tparams, params, typ_ret)?;
    let constant = Constant { name: name.clone(), typ: typ.clone() };
    if is_builtin && support::BUILTINS.contains(&qid.id.node.as_ref()) {
        let def = Def {
            keyword: DefKeyword::Def,
            is_noncomputable: false,
            name: name.clone(),
            params: Vec::new(),
            typ,
            body: Term::Name(support::builtin(&qid.id.node)),
        };
        return Ok((Decl::new(DeclKind::Def(def)), "def"));
    }
    if typs.is_inhabited(&typ_ret.node) {
        Ok((Decl::new(DeclKind::Opaque(constant)), "opaque"))
    } else {
        Ok((Decl::new(DeclKind::Axiom(constant)), "axiom"))
    }
}

/// The builtins Lean has only an axiom for, by `Mod#id`.
///
/// An interaction tree cannot run an axiom, so it asks the host for these.
fn hosted(spec: &Spec, typs: &Typs<'_>) -> HashSet<String> {
    spec.iter()
        .flat_map(|module| &module.defs)
        .filter_map(|def| match &def.node {
            DefKind::MetaFunc(MetaFuncDef::Builtin(func))
                if !support::BUILTINS.contains(&func.qid.id.node.as_ref())
                    && !typs.is_inhabited(&func.typ.node) =>
            {
                Some(table::key(&func.qid))
            }
            _ => None,
        })
        .collect()
}

/// Declares the builtin and extern functions and the extern relations.
fn hosts(spec: &Spec, typs: &Typs<'_>, homes: &HashMap<String, Vec<String>>) -> Vec<Block> {
    let table = typs.table;
    let mut blocks = Vec::new();
    for def in spec.iter().flat_map(|module| &module.defs) {
        let (name, kind, qid, result) = match &def.node {
            DefKind::Rel(RelDef::Extern(rel)) => {
                let name = &table.rels[&table::key(&rel.qid)].name;
                let result = prop::typ_of_rel(typs, &rel.not_typ).map(|typ| {
                    let constant = Constant { name: name.clone(), typ };
                    (Decl::new(DeclKind::Opaque(constant)), "opaque")
                });
                (name, "extern", &rel.qid, result)
            }
            DefKind::MetaFunc(MetaFuncDef::Extern(func)) => {
                let name = &table.funcs[&table::key(&func.qid)].name;
                let result =
                    host_func(typs, name, false, &func.qid, &func.tparams, &func.params, &func.typ);
                (name, "extern", &func.qid, result)
            }
            DefKind::MetaFunc(MetaFuncDef::Builtin(func)) => {
                let name = &table.funcs[&table::key(&func.qid)].name;
                let result =
                    host_func(typs, name, true, &func.qid, &func.tparams, &func.params, &func.typ);
                (name, "builtin", &func.qid, result)
            }
            _ => continue,
        };
        let text = table::key(qid);
        // A host declaration without a Lean type is left out and recorded
        let (decls, form, reason) = match result {
            Ok((decl, form)) => (vec![decl], form, String::new()),
            Err(reason) => (Vec::new(), "placeholder", reason),
        };
        let record = Record {
            name: name.clone(),
            kind,
            source: text.clone(),
            form,
            reason,
            file: ModPath::default(),
        };
        blocks.push(Block {
            decls,
            layer: Layer::Host,
            home: homes.get(&text).cloned().unwrap_or_default(),
            is_recursive: false,
            records: vec![record],
        });
    }
    blocks
}

// == Blocks

/// Groups declarations that refer to each other, each group after those it refers to.
fn group(items: Vec<Item>, layer: Layer, homes: &HashMap<String, Vec<String>>) -> Vec<Block> {
    let indices: HashMap<Vec<Seg>, usize> = items
        .iter()
        .enumerate()
        .flat_map(|(idx, item)| {
            item.decl
                .names()
                .into_iter()
                .map(move |name| (name.owner().to_vec(), idx))
        })
        .collect();
    let edges: Vec<Vec<usize>> = items
        .iter()
        .map(|item| {
            let mut refs = Vec::new();
            item.decl.visit(&mut |term| {
                if let Term::Name(name) = term
                    && let Some(idx) = indices.get(name.owner())
                    && !refs.contains(idx)
                {
                    refs.push(*idx);
                }
            });
            refs
        })
        .collect();
    let mut items: Vec<Option<Item>> = items.into_iter().map(Some).collect();
    let mut blocks = Vec::new();
    for component in order::sccs(&edges) {
        let members: Vec<Item> = component
            .iter()
            .map(|idx| items[*idx].take().expect("a declaration is in one group"))
            .collect();
        let home = homes.get(&members[0].home).cloned().unwrap_or_default();
        let is_recursive = members.len() > 1;
        let mut decls = Vec::new();
        let mut records = Vec::new();
        for member in members {
            decls.push(member.decl);
            records.push(member.record);
        }
        if is_recursive {
            decls = vec![Decl::new(DeclKind::Mutual(decls))];
        }
        blocks.push(Block { decls, layer, home, is_recursive, records });
    }
    blocks
}

/// The comment at the top of a generated file.
fn doc(layer: Layer) -> &'static str {
    match layer {
        Layer::Typ => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             syntax → inductive (Type); a struct → structure; an alias → abbrev"
        }
        Layer::Host => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             builtin, extern → a definition from SpecTec.Builtin, or opaque,\n\
             or axiom when the result type has no known inhabitant"
        }
        Layer::Rel => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             dec / def       → inductive (Prop) over inputs and result; a clause → a constructor\n\
             relation / rule → inductive (Prop); a rule → a constructor\n\
             premise         → a hypothesis of the constructor\n\
             otherwise       → a hypothesis `¬ …Prior inputs` or `¬ ∃ r, …Ok inputs r`"
        }
        Layer::Sig => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             One request per `hint(itree)` definition and per extern:\n\
             its inputs are the arguments and its answer type is the index.\n\
             The requests of a module are a type `Exec.Req_Mod`,\n\
             and `Exec.Req` has one constructor per such type."
        }
        Layer::Body => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             instructions of a block → alternatives `a <|> b`\n\
             condition, case, shape   → `SpecTec.check c`, or `| failure` on a pattern\n\
             function or relation     → `let y ← call (Exec.Req.Mod (Exec.Req_Mod.f x))`\n\
             if a relation holds      → `SpecTec.attempt`, then `Option.isSome`\n\
             result                   → `pure v`"
        }
        Layer::Tie => {
            "Generated by `p4spectec lean`. Do not edit.\n\n\
             `Exec.handle host call` answers a request with its body;\n\
             the host answers an extern and a definition without a body."
        }
    }
}

/// The options a file of the layer sets besides the common ones.
fn options(layer: Layer) -> Vec<(&'static str, &'static str)> {
    match layer {
        // The lemmas Lean generates per inductive cost time no proof here needs
        Layer::Rel => vec![("genInjectivity", "false"), ("genSizeOfSpec", "false")],
        _ => Vec::new(),
    }
}

/// Places the blocks in files and gathers the files and records.
fn files(mut blocks: Vec<Block>, root: &ModPath) -> (Vec<ast::File>, Vec<Record>) {
    let paths = layout::place(&blocks, root);
    layout::relocate(&mut blocks, &paths);
    let mut files: Vec<ast::File> = Vec::new();
    let mut indices: HashMap<ModPath, usize> = HashMap::new();
    let mut records = Vec::new();
    for (block, path) in blocks.into_iter().zip(paths) {
        let idx = *indices.entry(path.clone()).or_insert_with(|| {
            files.push(ast::File {
                path: path.clone(),
                doc: String::from(doc(block.layer)),
                imports_extra: Vec::new(),
                options: options(block.layer),
                decls: Vec::new(),
            });
            files.len() - 1
        });
        files[idx].decls.extend(block.decls);
        records.extend(
            block
                .records
                .into_iter()
                .map(|record| Record { file: path.clone(), ..record }),
        );
    }
    (files, records)
}

// == Targets

/// The targets of every definition with rules, after the rewriting passes.
///
/// `targets` holds what pass 0 read before the passes ran.
/// A definition a pass made carries the hints it inherited;
/// one made without hints serves the targets of the definitions that use it.
fn targets(spec: &Spec, targets: &hint::Targets) -> hint::Targets {
    let mut targets = targets.clone();
    let mut texts_open = HashSet::new();
    for def in spec.iter().flat_map(|module| &module.defs) {
        let Some((text, _)) = graph::callee(def) else { continue };
        // Only a definition made by a pass is missing
        if targets.contains_key(&text) {
            continue;
        }
        let target = hint::target_of(&hint::targets(def));
        if target == hint::Target::default() {
            texts_open.insert(text.clone());
        }
        targets.insert(text, target);
    }
    // Spread the targets of the users to the definitions made without hints
    let callees = graph::callees(spec);
    let graph_refs = graph::graph(&callees);
    loop {
        let mut is_changed = false;
        for (text, refs) in &graph_refs {
            let Some(target) = targets.get(text).copied() else { continue };
            for text_ref in refs
                .iter()
                .filter(|text_ref| texts_open.contains(*text_ref))
            {
                let target_ref = targets
                    .get_mut(text_ref)
                    .expect("an open definition has a target");
                let target_new = hint::Target {
                    prop: target_ref.prop || target.prop,
                    itree: target_ref.itree || target.itree,
                };
                is_changed |= target_new != *target_ref;
                *target_ref = target_new;
            }
        }
        if !is_changed {
            break;
        }
    }
    targets
}

// == Entry

/// Translates an AL specification, after the `leanprep` passes, to Lean files.
///
/// `analysis` is what `leanprep::analyze` found before the passes ran.
///
/// `spec_sl` is the same specification structured, for the interaction trees.
pub fn generate(
    spec: &Spec,
    spec_sl: &sl::ast::Spec,
    analysis: &Analysis,
    options: &Options,
) -> Output {
    let targets = targets(spec, &analysis.targets);
    // Write bindings back as patterns, unless asked to keep the AL as it is
    let spec_inlined =
        if options.keeps_bindings { spec.clone() } else { prop::inline::apply(spec.clone()).0 };
    let mut table = Table::new(spec);
    let plan = prop::plan(&spec_inlined, &mut table, &targets, analysis);
    let hosted = hosted(spec, &Typs { table: &table });
    let mut reqs = exec::plan(spec_sl, &mut table, &targets, hosted);
    let typs = Typs { table: &table };
    let homes = layout::homes(spec);
    let mut stats = Stats::default();
    let mut blocks = typdef::blocks(spec, &typs, &[ast::Name::lib("BEq")]);
    blocks.extend(hosts(spec, &typs, &homes));
    if options.emits_prop {
        let items =
            prop::generate(&spec_inlined, &typs, &targets, analysis, &plan, options, &mut stats);
        blocks.extend(group(items, Layer::Rel, &homes));
    }
    let mut fallbacks = Vec::new();
    if options.emits_itree {
        let (blocks_tree, fallbacks_tree) =
            exec::generate(spec_sl, &typs, &targets, &mut reqs, &homes, &mut stats);
        blocks.extend(blocks_tree);
        fallbacks = fallbacks_tree;
    }
    let (files, records) = files(blocks, &ModPath::new(&options.root));
    Output { files, records, fallbacks, stats }
}

/// The Lake configuration of an output directory with the given root module.
pub fn lakefile(root: &str) -> String {
    format!(
        "name = \"{root}\"\ndefaultTargets = [\"{root}\"]\n\n\
         [[lean_lib]]\nname = \"SpecTec\"\n\n[[lean_lib]]\nname = \"{root}\"\n"
    )
}

/// The root file of the output, which imports every generated file.
pub fn root(output: &Output, options: &Options) -> ast::File {
    ast::File {
        path: ModPath::new(&options.root),
        doc: String::from(
            "Generated by `p4spectec lean`. Do not edit.\n\nImports every generated file.",
        ),
        imports_extra: output.files.iter().map(|file| file.path.clone()).collect(),
        options: Vec::new(),
        decls: Vec::new(),
    }
}
