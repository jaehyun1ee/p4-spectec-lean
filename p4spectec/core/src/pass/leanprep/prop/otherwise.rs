//! Pass 4: how each otherwise is negated in the generated relations
//!
//! An inductive relation cannot assume that it does not hold itself,
//! so the rules an otherwise negates must not lead back to it.
//! `classify` decides this for every `hint(prop)` definition:
//!
//! ```text
//! def $is_numeric(_) = false -- otherwise     Prior: negate the rules before it
//! rule Cast_neq/fail: ... -- otherwise        Success: split off the rules before it
//! ```
//!
//! `Cast_neq/tuple` asks `Cast` for `OK` and the otherwise gives `FAIL`,
//! so the rules before the otherwise never need its result
//! and can be defined first as a relation of their own.
//! A rule that may need the otherwise result is reported instead.
//! The specification is only read; the generator does the splitting.
//!
//! Read the AL before pass 3: unrolling moves the result an iterated
//! premise asks for into its helper, out of sight of this pass.

use std::collections::{BTreeMap, BTreeSet};

use crate::lang::{al::ast::*, common::prim, il::ast::OptPattern, traits::print::Print};

use super::super::flatten::text_qid;
use super::super::hint::Targets;
use super::super::unroll::text_name;
use super::super::util::graph::{self, Callee, Graph, Rule};

/// How the otherwise of one definition is printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Negation {
    /// Negate a relation built from the rules before the otherwise.
    Prior,
    /// Define the rules before the otherwise first, then negate that relation.
    Success,
}

/// What the reading found, by the text of each definition's name.
#[derive(Debug, Default)]
pub struct Negations {
    /// The definitions with an otherwise, and how to print it.
    pub otherwise: BTreeMap<String, Negation>,
    /// Definitions that recurse without asking for a result,
    /// which `Prior` assumes to conclude whenever their inputs match.
    pub assumed: BTreeSet<String>,
}

/// The result a premise asks of a definition that leads back.
enum Required<'a> {
    /// The premise does not lead back.
    Nothing,
    /// Any result will do.
    Any,
    /// Each result position must match all of its shapes.
    Shapes(Vec<Vec<Shape<'a>>>),
    /// The premise tests whether a relation holds.
    Held,
}

/// What a rule asks a result to look like.
enum Shape<'a> {
    /// The result is matched against, or equal to, an expression.
    Exp(&'a Exp),
    /// The result is tested with `matches`.
    Pattern(&'a Pattern),
}

/// Strips the iterations around an expression.
fn exp_inner(exp: &Exp) -> &Exp {
    let mut exp_inner = exp;
    while let ExpKind::Iter(exp_iterated, _) = &exp_inner.node {
        exp_inner = exp_iterated;
    }
    exp_inner
}

/// The text of the variable an expression is, under any iterations.
fn text_var(exp: &Exp) -> Option<String> {
    match &exp_inner(exp).node {
        ExpKind::Name(name) => Some(text_name(name)),
        _ => None,
    }
}

/// The two sides of an equality test.
fn sides(exp: &Exp) -> Option<(&Exp, &Exp)> {
    match &exp_inner(exp).node {
        ExpKind::Cmp(CmpOp::Bool(prim::bool::CmpOp::Eq), _, exp_l, exp_r) => Some((exp_l, exp_r)),
        _ => None,
    }
}

/// The definition an expression calls at its top, under any iterations.
fn text_called(exp: &Exp) -> Option<String> {
    match &exp_inner(exp).node {
        ExpKind::Call(Name::Qualified(qid), _, _) => Some(text_qid(qid)),
        _ => None,
    }
}

/// The shapes a result must have: its own, or what the rule tests its variable against.
///
/// ```text
/// -- Cast: t_a -> t_b : castResult
/// -- if castResult matches OK          the shape `OK`
/// ```
fn shapes<'a>(exp: &'a Exp, rule: &Rule<'a>) -> Vec<Shape<'a>> {
    let Some(text) = text_var(exp) else { return vec![Shape::Exp(exp)] };
    let is_var = |exp: &Exp| text_var(exp).as_ref() == Some(&text);
    let mut shapes = Vec::new();
    for prem in &rule.prems {
        match &graph::prem_inner(prem).node {
            PremKind::If(prem_if) => match &exp_inner(&prem_if.exp).node {
                // A `matches` test on the variable
                ExpKind::Match(exp_tested, pattern) if is_var(exp_tested) => {
                    shapes.push(Shape::Pattern(pattern));
                }
                // An equality with the variable on either side
                _ => match sides(&prem_if.exp) {
                    Some((exp_l, exp_r)) if is_var(exp_l) => shapes.push(Shape::Exp(exp_r)),
                    Some((exp_l, exp_r)) if is_var(exp_r) => shapes.push(Shape::Exp(exp_l)),
                    _ => {}
                },
            },
            // A destructuring of the variable
            PremKind::Let(prem_let) if is_var(&prem_let.exp_r) => {
                shapes.push(Shape::Exp(&prem_let.exp_l));
            }
            _ => {}
        }
    }
    shapes
}

/// What a premise asks of the definitions that lead back.
fn required<'a>(
    prem: &'a Prem,
    rule: &Rule<'a>,
    leads_back: &dyn Fn(&str) -> bool,
) -> Required<'a> {
    let is_back = |exp: &Exp| text_called(exp).is_some_and(|text| leads_back(&text));
    let mut refs = BTreeSet::new();
    graph::refs_prem(prem, &mut refs);
    if !refs.iter().any(|text| leads_back(text)) {
        return Required::Nothing;
    }
    let of_shapes = |shapes: Vec<Vec<Shape<'a>>>| {
        if shapes.iter().all(Vec::is_empty) { Required::Any } else { Required::Shapes(shapes) }
    };
    match &graph::prem_inner(prem).node {
        // An invocation asks for its output positions
        PremKind::Rule(prem_rule) if leads_back(&text_qid(&prem_rule.qid)) => {
            let idxs_input: BTreeSet<usize> = prem_rule
                .input_hint
                .indices()
                .iter()
                .map(|idx| idx.node)
                .collect();
            of_shapes(
                prem_rule
                    .not_exp
                    .args()
                    .iter()
                    .enumerate()
                    .filter(|(idx, _)| !idxs_input.contains(idx))
                    .map(|(_, exp)| shapes(exp, rule))
                    .collect(),
            )
        }
        // A test of whether a relation holds asks for more than a result
        PremKind::IfHold(prem_hold) if leads_back(&text_qid(&prem_hold.qid)) => Required::Held,
        PremKind::IfNotHold(prem_hold) if leads_back(&text_qid(&prem_hold.qid)) => Required::Held,
        // A binding of a call asks for what it binds
        PremKind::Let(prem_let) if is_back(&prem_let.exp_r) => {
            of_shapes(vec![shapes(&prem_let.exp_l, rule)])
        }
        // An equality with a call asks for its other side
        PremKind::If(prem_if) => match sides(&prem_if.exp) {
            Some((exp_l, exp_r)) if is_back(exp_r) => of_shapes(vec![shapes(exp_l, rule)]),
            Some((exp_l, exp_r)) if is_back(exp_l) => of_shapes(vec![shapes(exp_r, rule)]),
            _ => Required::Any,
        },
        // A call nested in an expression passes its result on untested
        _ => Required::Any,
    }
}

/// Tells whether one value can match both patterns.
///
/// `OK` and `FAIL` cannot, `eps` and `eps` can, and a variable can match anything.
/// Forms this does not compare count as able to match.
fn overlaps(exp_a: &Exp, exp_b: &Exp) -> bool {
    let unwrap = |exp| match &exp_inner(exp).node {
        ExpKind::UpCast(_, exp_cast) | ExpKind::DownCast(_, exp_cast) => (true, &**exp_cast),
        _ => (false, exp_inner(exp)),
    };
    let ((is_cast_a, exp_a), (is_cast_b, exp_b)) = (unwrap(exp_a), unwrap(exp_b));
    match (&exp_a.node, &exp_b.node) {
        // A variable matches anything
        (ExpKind::Name(_), _) | (_, ExpKind::Name(_)) => true,
        // An absent option matches no value cast into the option
        (ExpKind::Opt(None), _) if is_cast_b => false,
        (_, ExpKind::Opt(None)) if is_cast_a => false,
        (ExpKind::Opt(exp_a), ExpKind::Opt(exp_b)) => match (exp_a, exp_b) {
            (None, None) => true,
            (Some(exp_a), Some(exp_b)) => overlaps(exp_a, exp_b),
            _ => false,
        },
        // Literals match when equal
        (ExpKind::Bool(bool_a), ExpKind::Bool(bool_b)) => bool_a == bool_b,
        (ExpKind::Num(num_a), ExpKind::Num(num_b)) => num_a == num_b,
        (ExpKind::Text(text_a), ExpKind::Text(text_b)) => text_a == text_b,
        // Constructors match when the same and their arguments match
        (ExpKind::Case(not_a), ExpKind::Case(not_b)) => {
            not_a.mixop() == not_b.mixop()
                && not_a
                    .args()
                    .iter()
                    .zip(not_b.args())
                    .all(|(exp_a, exp_b)| overlaps(exp_a, exp_b))
        }
        (ExpKind::Tuple(exps_a), ExpKind::Tuple(exps_b))
        | (ExpKind::List(exps_a), ExpKind::List(exps_b)) => {
            exps_a.len() == exps_b.len()
                && exps_a
                    .iter()
                    .zip(exps_b)
                    .all(|(exp_a, exp_b)| overlaps(exp_a, exp_b))
        }
        _ => true,
    }
}

/// Tells whether one value can have the shape and match the pattern.
fn fits(shape: &Shape<'_>, exp_else: &Exp) -> bool {
    let pattern = match shape {
        Shape::Exp(exp) => return overlaps(exp, exp_else),
        Shape::Pattern(pattern) => pattern,
    };
    let is_cast = matches!(&exp_inner(exp_else).node, ExpKind::UpCast(..));
    match (pattern, &exp_inner(exp_else).node) {
        // A constructor test fits that constructor alone
        (Pattern::Case(mixop), ExpKind::Case(not_else)) => mixop == not_else.mixop(),
        // A presence test fits a present option, or a value cast into one
        (Pattern::Opt(OptPattern::Some), ExpKind::Opt(exp_opt)) => exp_opt.is_some(),
        (Pattern::Opt(OptPattern::None), ExpKind::Opt(exp_opt)) => exp_opt.is_none(),
        (Pattern::Opt(OptPattern::None), _) if is_cast => false,
        _ => true,
    }
}

/// Classifies one otherwise from what the rules before it ask of the definition.
fn classify_callee(
    text: &str,
    callee: &Callee<'_>,
    rule_else: &Rule<'_>,
    graph: &Graph,
    negations: &mut Negations,
) -> Result<Negation, String> {
    let leads_back =
        |text_ref: &str| text_ref != graph::TEXT_PARAM && graph::reaches(graph, text_ref, text);
    let mut negation = Negation::Prior;
    for rule in &callee.rules {
        // A result computed by recursion is assumed to exist
        let mut refs_output = BTreeSet::new();
        for exp in &rule.outputs {
            graph::refs_exp(exp, &mut refs_output);
        }
        if refs_output.iter().any(|text_ref| leads_back(text_ref)) {
            negations.assumed.insert(String::from(text));
        }
        for prem in &rule.prems {
            match required(prem, rule, &leads_back) {
                Required::Nothing => {}
                // A result passed on untested is assumed to exist
                Required::Any => {
                    negations.assumed.insert(String::from(text));
                }
                // A result the otherwise cannot give leaves the earlier rules closed
                Required::Shapes(shapes) => {
                    let is_met = shapes.len() != rule_else.outputs.len()
                        || shapes
                            .iter()
                            .zip(&rule_else.outputs)
                            .all(|(shapes, exp_else)| {
                                shapes.iter().all(|shape| fits(shape, exp_else))
                            });
                    if is_met {
                        return Err(format!(
                            "{text}: `{}` may need the result of the otherwise",
                            Print::to_string(*prem).trim()
                        ));
                    }
                    negation = Negation::Success;
                }
                Required::Held => {
                    return Err(format!(
                        "{text}: `{}` tests a relation that leads back to {text}",
                        Print::to_string(*prem).trim()
                    ));
                }
            }
        }
    }
    Ok(negation)
}

/// Classifies the otherwise of every `hint(prop)` definition.
///
/// Returns the classification with what could not be classified,
/// which includes a not-hold premise on a relation that leads back
/// to the definition the premise is in.
pub fn classify(spec: &Spec, targets: &Targets) -> (Negations, Vec<String>) {
    let callees = graph::callees(spec);
    let graph = graph::graph(&callees);
    let mut negations = Negations::default();
    let mut errors = Vec::new();
    for (text, callee) in &callees {
        if !targets.get(text).is_some_and(|target| target.prop) {
            continue;
        }
        // Classify the otherwise
        if let Some(rule_else) = &callee.rule_else {
            match classify_callee(text, callee, rule_else, &graph, &mut negations) {
                Ok(negation) => {
                    negations.otherwise.insert(text.clone(), negation);
                }
                Err(error) => errors.push(error),
            }
        }
        // Report a relation that must not hold but leads back here
        for rule in callee.rules.iter().chain(&callee.rule_else) {
            for prem in &rule.prems {
                let PremKind::IfNotHold(prem_not) = &graph::prem_inner(prem).node else {
                    continue;
                };
                let text_not = text_qid(&prem_not.qid);
                if graph::reaches(&graph, &text_not, text) {
                    errors.push(format!("{text}: {text_not} must not hold but leads back"));
                }
            }
        }
    }
    errors.sort();
    errors.dedup();
    (negations, errors)
}
