//! Which definitions each relation and function refers to
//!
//! `callees` views every defined relation, defined function, and table
//! as its ordinary rules and its otherwise rule.
//! `graph` maps each of them to the definitions its rules refer to:
//!
//! ```text
//! Cast#Cast_neq -> { Cast#Cast }      -- (Cast: t_a -> t_b : OK)*
//! ```
//!
//! `reaches` follows the graph, so a pass can ask
//! whether a reference leads back to the definition it is in.
//! Definitions are keyed by the text of their name,
//! since a name also carries the span of the reference.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::lang::al::ast::*;
use crate::pass::leanprep::flatten;

use super::walk;

/// One rule, clause, or table row, as borrowed parts.
pub struct Rule<'a> {
    pub prems: Vec<&'a Prem>,
    pub outputs: Vec<&'a Exp>,
}

/// A definition as its ordinary rules and its otherwise rule.
pub struct Callee<'a> {
    pub rules: Vec<Rule<'a>>,
    pub rule_else: Option<Rule<'a>>,
}

/// The definitions each definition refers to, by the text of their names.
pub type Graph = HashMap<String, BTreeSet<String>>;

/// Marks a call of a function the definition receives as a parameter.
pub const TEXT_PARAM: &str = "<param>";

/// Strips the iterations around a premise.
pub fn prem_inner(prem: &Prem) -> &Prem {
    let mut prem_inner = prem;
    while let PremKind::Iter(prem_iter) = &prem_inner.node {
        prem_inner = &prem_iter.prem;
    }
    prem_inner
}

/// Adds the functions `exp` calls or passes on.
pub fn refs_exp(exp: &Exp, refs: &mut BTreeSet<String>) {
    walk::visit_exp(exp, &mut |exp| {
        let ExpKind::Call(name, _, args) = &exp.node else { return };
        match name {
            Name::Qualified(qid) => refs.insert(flatten::text_qid(qid)),
            Name::Bare(_) => refs.insert(String::from(TEXT_PARAM)),
        };
        for arg in args {
            if let ArgKind::Def(Name::Qualified(qid)) = &arg.node {
                refs.insert(flatten::text_qid(qid));
            }
        }
    });
}

/// Adds the relations and functions a premise refers to.
pub fn refs_prem(prem: &Prem, refs: &mut BTreeSet<String>) {
    match &prem_inner(prem).node {
        PremKind::Rule(prem) => {
            refs.insert(flatten::text_qid(&prem.qid));
        }
        PremKind::IfHold(prem) => {
            refs.insert(flatten::text_qid(&prem.qid));
        }
        PremKind::IfNotHold(prem) => {
            refs.insert(flatten::text_qid(&prem.qid));
        }
        PremKind::If(_) | PremKind::Let(_) | PremKind::Debug(_) | PremKind::Iter(_) => {}
    }
    walk::prem_exps(prem, &mut |exp| refs_exp(exp, refs));
}

/// The references of a rule, from its premises and its outputs.
pub fn refs_rule(rule: &Rule<'_>) -> BTreeSet<String> {
    let mut refs = BTreeSet::new();
    for prem in &rule.prems {
        refs_prem(prem, &mut refs);
    }
    for exp in &rule.outputs {
        refs_exp(exp, &mut refs);
    }
    refs
}

/// A rule as its group's shared match followed by its own path.
fn rule_of_rel<'a>(rule_match: &'a RuleMatch, rule_path: &'a RulePath) -> Rule<'a> {
    Rule {
        prems: rule_match.prems.iter().chain(&rule_path.prems).collect(),
        outputs: rule_path.res.iter().collect(),
    }
}

/// A clause as its premises and its result.
fn rule_of_clause(clause: &ClauseKind) -> Rule<'_> {
    Rule { prems: clause.prems.iter().collect(), outputs: vec![&clause.ret] }
}

/// Views a definition as rules, unless the host or a type defines it.
pub fn callee(def: &Def) -> Option<(String, Callee<'_>)> {
    match &def.node {
        // A relation: one rule per path of each group
        DefKind::Rel(RelDef::Defined(rel)) => {
            let rules = rel
                .rule_groups
                .iter()
                .flat_map(|group| {
                    let rule_match = &group.node.rule_match;
                    group
                        .node
                        .rule_paths
                        .iter()
                        .map(move |rule_path| rule_of_rel(rule_match, rule_path))
                })
                .collect();
            let rule_else = rel
                .else_group
                .as_ref()
                .map(|group| rule_of_rel(&group.node.rule_match, &group.node.rule_path));
            Some((flatten::text_qid(&rel.qid), Callee { rules, rule_else }))
        }
        // A function: one rule per clause
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => {
            let rules = func
                .clauses
                .iter()
                .map(|clause| rule_of_clause(&clause.node))
                .collect();
            let rule_else = func
                .else_clause
                .as_ref()
                .map(|clause| rule_of_clause(&clause.node.clause));
            Some((flatten::text_qid(&func.qid), Callee { rules, rule_else }))
        }
        // A table: one rule per row
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
            let rules = func
                .table_rows
                .iter()
                .map(|row| Rule {
                    prems: row.node.prems.iter().collect(),
                    outputs: vec![&row.node.ret],
                })
                .collect();
            Some((flatten::text_qid(&func.qid), Callee { rules, rule_else: None }))
        }
        _ => None,
    }
}

/// Views every definition with rules, in source order.
pub fn callees(spec: &Spec) -> Vec<(String, Callee<'_>)> {
    spec.iter()
        .flat_map(|module| &module.defs)
        .filter_map(callee)
        .collect()
}

/// Builds the reference graph over every rule of every definition.
pub fn graph(callees: &[(String, Callee<'_>)]) -> Graph {
    let mut graph = Graph::new();
    for (text, callee) in callees {
        let refs = graph.entry(text.clone()).or_default();
        for rule in callee.rules.iter().chain(&callee.rule_else) {
            refs.extend(refs_rule(rule));
        }
    }
    graph
}

/// Tells whether `text_from` refers to `text_to`, directly or through others.
pub fn reaches(graph: &Graph, text_from: &str, text_to: &str) -> bool {
    let mut texts_seen: HashSet<&str> = HashSet::new();
    let mut texts_todo = vec![text_from];
    while let Some(text) = texts_todo.pop() {
        if text == text_to {
            return true;
        }
        if !texts_seen.insert(text) {
            continue;
        }
        if let Some(refs) = graph.get(text) {
            texts_todo.extend(refs.iter().map(String::as_str));
        }
    }
    false
}
