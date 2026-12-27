//! The relations of a specification as inductive propositions
//!
//! `plan` names the helper relations the otherwise rules need,
//! and `generate` translates every `hint(prop)` definition:
//!
//! ```text
//! Prior    is_numericPrior, then is_numeric with `¬ is_numericPrior …`
//! Success  CastOk, Cast_listOk, Cast_neqOk, then Cast_neq from Cast_neqOk
//! ```
//!
//! A `Success` definition is split from the rules before its otherwise.
//! Those rules may reach the definition again through others,
//! so every definition of its recursion gets a copy that refers
//! to the copies alone; the definition itself is then two constructors.

mod def;
pub mod exp;
pub mod inline;

use std::collections::{BTreeSet, HashMap};

use crate::lang::al::ast::*;

use crate::pass::leanprep::{
    Analysis,
    hint::Targets,
    prop::otherwise::Negation,
    util::graph::{self, Graph},
};

use super::{
    Item, Options, Record,
    ast::{self, Constant, Decl, DeclKind, NameKind},
    order,
    table::Table,
    typ::{Res, Typs},
};

use def::{Defs, Else};
pub use def::{Source, typ_of_rel};
use exp::Stats;

/// How the otherwise of one definition is stated.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stated {
    /// There is no otherwise.
    Absent,
    Prior,
    Success,
    /// Pass 4 could not classify the otherwise.
    Unclassified,
}

/// The names `generate` gives to the helper relations, by `Mod#id`.
#[derive(Default)]
pub struct Plan {
    /// The relation over the inputs an earlier rule applies to.
    names_prior: HashMap<String, ast::Name>,
    /// The copy of a definition that leaves a `Success` otherwise out.
    names_ok: HashMap<String, ast::Name>,
    /// The definitions that recur with each definition, itself included.
    groups: HashMap<String, Vec<String>>,
    graph: Graph,
    stated: HashMap<String, Stated>,
}

/// The module and identifier of a printed name `Mod#id`.
fn split(text: &str) -> (&str, &str) {
    text.split_once('#').unwrap_or(("", text))
}

/// The `hint(prop)` definitions with rules, in source order.
fn sources<'a>(spec: &'a Spec, targets: &Targets) -> Vec<Source<'a>> {
    spec.iter()
        .flat_map(|module| &module.defs)
        .filter_map(Source::new)
        .filter(|source| targets.get(&source.text).is_some_and(|target| target.prop))
        .collect()
}

/// Names the helper relations of every `hint(prop)` definition.
pub fn plan(spec: &Spec, table: &mut Table, targets: &Targets, analysis: &Analysis) -> Plan {
    let sources = sources(spec, targets);
    let callees = graph::callees(spec);
    let graph = graph::graph(&callees);
    let mut plan = Plan { graph, ..Plan::default() };
    // Group the definitions that refer to each other
    let texts: Vec<&str> = sources.iter().map(|source| source.text.as_str()).collect();
    let indices: HashMap<&str, usize> = texts
        .iter()
        .enumerate()
        .map(|(idx, text)| (*text, idx))
        .collect();
    let edges: Vec<Vec<usize>> = texts
        .iter()
        .map(|text| {
            let refs = plan.graph.get(*text);
            refs.into_iter()
                .flatten()
                .filter_map(|text_ref| indices.get(text_ref.as_str()).copied())
                .collect()
        })
        .collect();
    for component in order::sccs(&edges) {
        let group: Vec<String> = component
            .iter()
            .map(|idx| String::from(texts[*idx]))
            .collect();
        for text in &group {
            plan.groups.insert(text.clone(), group.clone());
        }
    }
    // Read how the analysis classified each otherwise
    for source in &sources {
        let stated = match (&source.rule_else, analysis.negations.otherwise.get(&source.text)) {
            (None, _) => Stated::Absent,
            (Some(_), Some(Negation::Prior)) => Stated::Prior,
            (Some(_), Some(Negation::Success)) => Stated::Success,
            (Some(_), None) => Stated::Unclassified,
        };
        plan.stated.insert(source.text.clone(), stated);
    }
    // Name the helpers in source order, so the names do not depend on hashing
    for source in &sources {
        let (text_module, text_id) = split(&source.text);
        if plan.stated[&source.text] == Stated::Prior {
            let name = table.global(NameKind::Rel, text_module, &format!("{text_id}Prior"));
            plan.names_prior.insert(source.text.clone(), name);
        }
        let is_split = plan.groups[&source.text]
            .iter()
            .any(|text| plan.stated[text] == Stated::Success);
        if is_split {
            let name = table.global(NameKind::Rel, text_module, &format!("{text_id}Ok"));
            plan.names_ok.insert(source.text.clone(), name);
        }
    }
    plan
}

/// The Lean name of a definition with rules.
fn name_of(table: &Table, source: &Source<'_>) -> ast::Name {
    match source.key.strip_prefix('$') {
        Some(text) => table.funcs[text].name.clone(),
        None => table.rels[&source.key].name.clone(),
    }
}

/// Translates every `hint(prop)` definition of a specification.
///
/// A definition that has no translation, or that `options` asks for,
/// is declared as an axiom of its type and recorded with the reason.
pub fn generate(
    spec: &Spec,
    typs: &Typs<'_>,
    targets: &Targets,
    analysis: &Analysis,
    plan: &Plan,
    options: &Options,
    stats: &mut Stats,
) -> Vec<Item> {
    let table = typs.table;
    let sources = sources(spec, targets);
    let renames_none = HashMap::new();
    let mut items = Vec::new();
    for source in &sources {
        let name = name_of(table, source);
        let kind = if source.key.starts_with('$') { "function" } else { "relation" };
        let stated = plan.stated[&source.text];
        let group = &plan.groups[&source.text];
        // The copies of a recursion refer to each other
        let renames_ok: HashMap<String, ast::Name> = sources
            .iter()
            .filter(|source_member| group.contains(&source_member.text))
            .filter_map(|source_member| {
                let name_ok = plan.names_ok.get(&source_member.text)?;
                Some((source_member.key.clone(), name_ok.clone()))
            })
            .collect();
        let is_back = |text_ref: &str| {
            text_ref != graph::TEXT_PARAM && graph::reaches(&plan.graph, text_ref, &source.text)
        };
        let is_dropped = |prem: &Prem| {
            let mut refs = BTreeSet::new();
            graph::refs_prem(prem, &mut refs);
            refs.iter().any(|text_ref| is_back(text_ref))
        };
        let mut push = |name: &ast::Name, kind: &'static str, result: Res<Decl>| {
            let (decl, form, reason) = match result {
                Ok(decl) => (decl, "inductive", String::new()),
                // Stand an axiom of the same type in for what has no translation
                Err(reason) => match def::axiom(typs, source, name) {
                    Ok(decl) => (decl, "placeholder", reason),
                    Err(reason_typ) => {
                        let typ = ast::Term::Sort(ast::Sort::Prop);
                        let constant = Constant { name: name.clone(), typ };
                        (Decl::new(DeclKind::Axiom(constant)), "placeholder", reason_typ)
                    }
                },
            };
            let record = Record {
                name: name.clone(),
                kind,
                source: source.text.clone(),
                form,
                reason,
                file: ast::ModPath::default(),
            };
            items.push(Item { decl, home: source.text.clone(), record });
        };
        let is_axiomatized = options.axiomatized.contains(&super::print::name(&name));
        if is_axiomatized {
            push(&name, kind, Err(String::from("declared as an axiom on request")));
            continue;
        }
        if stated == Stated::Unclassified {
            let reason = analysis
                .unclassified
                .iter()
                .find(|error| error.starts_with(&format!("{}:", source.text)))
                .cloned()
                .unwrap_or_else(|| String::from("an otherwise the analysis did not classify"));
            push(&name, kind, Err(reason));
            continue;
        }
        // Declare the relation a `Prior` otherwise negates
        let name_prior = plan.names_prior.get(&source.text);
        if let Some(name_prior) = name_prior {
            let mut defs = Defs::new(typs, &renames_none, stats);
            let result = defs.prior(source, name_prior, &is_dropped);
            if let Ok((_, count)) = &result
                && *count > 0
            {
                stats.count("prior: definition assumed to conclude on its recursion");
            }
            push(name_prior, "prior", result.map(|(decl, _)| decl));
        }
        // Declare the copy that leaves a `Success` otherwise out
        let name_ok = plan.names_ok.get(&source.text);
        if let Some(name_ok) = name_ok {
            let mut defs = Defs::new(typs, &renames_ok, stats);
            let otherwise = match (stated, name_prior) {
                (Stated::Prior, Some(name_prior)) => Else::Prior(name_prior),
                _ => Else::Without,
            };
            push(name_ok, "success", defs.inductive(source, name_ok, otherwise));
        }
        // Declare the definition itself
        let mut defs = Defs::new(typs, &renames_none, stats);
        let otherwise = match (stated, name_prior, name_ok) {
            (Stated::Prior, Some(name_prior), _) => Else::Prior(name_prior),
            (Stated::Success, _, Some(name_ok)) => Else::Success(name_ok),
            _ => Else::Without,
        };
        push(&name, kind, defs.inductive(source, &name, otherwise));
    }
    items
}
