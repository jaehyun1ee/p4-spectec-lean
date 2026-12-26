//! Pass 0: which targets each definition is generated for
//!
//! Every relation and function with rules carries `hint(prop)`,
//! `hint(itree)`, both, or `hint(entry)`, and nothing is inferred:
//!
//! ```text
//! relation Type_expr: expr : type
//!   hint(input %0) hint(prop)
//!
//! dec $is_numeric(baseType) : bool
//!   hint(prop) hint(itree)
//! ```
//!
//! `collect` reads the hints and reports a definition without any,
//! and a definition that refers to one lacking its own target.
//! Extern and builtin definitions take no hint and serve both targets.
//! `hint(entry)` marks a definition only the command line calls:
//! it is generated for no target, and no other definition may refer to it.
//! `targets` copies the hints of a definition onto a helper made from it.

use std::collections::{HashMap, HashSet};

use crate::lang::al::ast::*;

use super::util::graph;

/// Names the hint that asks for an inductive relation.
pub const HINT_PROP: &str = "prop";
/// Names the hint that asks for an interaction tree.
pub const HINT_ITREE: &str = "itree";
/// Names the hint of a definition called only from outside the specification.
pub const HINT_ENTRY: &str = "entry";

/// The targets one definition is generated for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Target {
    pub prop: bool,
    pub itree: bool,
}

/// The target of every definition with rules, by the text of its name.
pub type Targets = HashMap<String, Target>;

/// Reads the target hints among the hints of a definition.
pub fn target_of(hints: &[Hint]) -> Target {
    let has = |text: &str| hints.iter().any(|hint| hint.id.node.as_ref() == text);
    Target { prop: has(HINT_PROP), itree: has(HINT_ITREE) }
}

/// The hints of a definition with rules.
fn hints_of(def: &Def) -> Option<&Vec<Hint>> {
    match &def.node {
        DefKind::Rel(RelDef::Defined(rel)) => Some(&rel.hints),
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => Some(&func.hints),
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => Some(&func.hints),
        _ => None,
    }
}

/// The hints of a definition with rules, for writing.
fn hints_of_mut(def: &mut Def) -> Option<&mut Vec<Hint>> {
    match &mut def.node {
        DefKind::Rel(RelDef::Defined(rel)) => Some(&mut rel.hints),
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => Some(&mut func.hints),
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => Some(&mut func.hints),
        _ => None,
    }
}

/// The target hints of a definition, for the helpers made from it.
pub fn targets(def: &Def) -> Vec<Hint> {
    hints_of(def)
        .into_iter()
        .flatten()
        .filter(|hint| matches!(hint.id.node.as_ref(), HINT_PROP | HINT_ITREE))
        .cloned()
        .collect()
}

/// Gives a generated definition the target hints of the one it came from.
pub fn inherit(def: &mut Def, hints: &[Hint]) {
    if let Some(hints_def) = hints_of_mut(def) {
        hints_def.extend(hints.iter().cloned());
    }
}

/// Reads the target of every definition and checks that references agree.
pub fn collect(spec: &Spec) -> Result<Targets, Vec<String>> {
    let mut targets = Targets::new();
    let mut errors = Vec::new();
    let mut entries = HashSet::new();
    // Read the hints, reporting a definition that names no target
    for def in spec.iter().flat_map(|module| &module.defs) {
        let Some((text, _)) = graph::callee(def) else { continue };
        let hints = hints_of(def).expect("a definition with rules has hints");
        let target = target_of(hints);
        // Set an entry point aside, which is generated for no target
        if hints.iter().any(|hint| hint.id.node.as_ref() == HINT_ENTRY) {
            if target != Target::default() {
                errors.push(format!("{text} has hint({HINT_ENTRY}) and a target hint"));
            }
            entries.insert(text);
            continue;
        }
        if target == Target::default() {
            errors.push(format!("{text} has neither hint({HINT_PROP}) nor hint({HINT_ITREE})"));
        }
        targets.insert(text, target);
    }
    // Report a reference to a definition that lacks the referring target
    let callees = graph::callees(spec);
    for (text, callee) in &callees {
        let Some(&target) = targets.get(text) else { continue };
        for rule in callee.rules.iter().chain(&callee.rule_else) {
            for text_ref in graph::refs_rule(rule) {
                if entries.contains(&text_ref) {
                    errors
                        .push(format!("{text} refers to {text_ref}, which has hint({HINT_ENTRY})"));
                }
                let Some(target_ref) = targets.get(&text_ref) else { continue };
                if target.prop && !target_ref.prop {
                    errors.push(format!(
                        "{text} has hint({HINT_PROP}) but refers to {text_ref}, which lacks it"
                    ));
                }
                if target.itree && !target_ref.itree {
                    errors.push(format!(
                        "{text} has hint({HINT_ITREE}) but refers to {text_ref}, which lacks it"
                    ));
                }
            }
        }
    }
    errors.sort();
    errors.dedup();
    if errors.is_empty() { Ok(targets) } else { Err(errors) }
}
