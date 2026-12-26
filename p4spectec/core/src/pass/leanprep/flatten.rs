//! Pass 2: function calls only at the top of a premise
//!
//! A call of a specification function nested in another expression
//! moves into a `let` premise of its own, innermost call first:
//!
//! ```text
//! -- Rel: $f($g(x)) : y      -- let c_0 = $g(x)
//!                            -- let c_1 = $f(c_0)
//!                            -- Rel: c_1 : y
//! ```
//!
//! A call under an iteration becomes an iterated `let`,
//! so it still runs once per element and not at all for no element.
//! Calls of builtin and extern functions stay where they are.
//! `apply` rewrites a specification; `nested` counts what is left.

use std::collections::HashSet;

use crate::lang::{al::ast::*, common::source::Span};

use crate::phrase;

use super::util::{make, walk};

// == Call classes

/// The text of a global name, which identifies it whatever its span.
pub(super) fn text_qid(qid: &QId) -> String {
    format!("{}#{}", qid.module.node, qid.id.node)
}

/// The builtin and extern functions, which the host evaluates.
pub(super) fn names_host(spec: &Spec) -> HashSet<String> {
    let mut names = HashSet::new();
    for def in spec.iter().flat_map(|module| &module.defs) {
        match &def.node {
            DefKind::MetaFunc(MetaFuncDef::Builtin(func)) => {
                names.insert(text_qid(&func.qid));
            }
            DefKind::MetaFunc(MetaFuncDef::Extern(func)) => {
                names.insert(text_qid(&func.qid));
            }
            _ => {}
        }
    }
    names
}

/// Whether `exp` calls a function the specification defines or receives.
pub(super) fn is_call(names_host: &HashSet<String>, exp: &Exp) -> bool {
    match &exp.node {
        ExpKind::Call(Name::Qualified(qid), _, _) => !names_host.contains(&text_qid(qid)),
        ExpKind::Call(Name::Bare(_), _, _) => true,
        _ => false,
    }
}

// == Rewrite

/// What pass 2 did, for the notes.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Calls moved into a `let` premise.
    pub hoisted: usize,
    /// Of those, calls moved into an iterated `let` premise.
    pub hoisted_iterated: usize,
}

/// A premise that binds a moved call, with the variables it binds.
struct Hoisted {
    prem: Prem,
    vars_bind: Vec<Var>,
}

/// The state of pass 2 over one specification.
struct Context {
    names_host: HashSet<String>,
    fresh: make::Fresh,
    stats: Stats,
}

impl Context {
    /// Replaces every specification call in `exp` by a variable.
    fn flatten(&mut self, exp: &mut Exp, hoisted: &mut Vec<Hoisted>) {
        if let ExpKind::Iter(exp_body, exp_iter) = &mut exp.node {
            // Bind the calls of the body once per element
            let mut hoisted_body = Vec::new();
            self.flatten(exp_body, &mut hoisted_body);
            if hoisted_body.is_empty() {
                return;
            }
            self.stats.hoisted_iterated += hoisted_body.len();
            Self::lift(hoisted_body, exp_iter.iter, &mut exp_iter.vars, hoisted);
            // Drop the variables only the moved calls read
            let mut texts_read = HashSet::new();
            walk::visit_exp(exp_body, &mut |exp| match &exp.node {
                ExpKind::Name(name) => {
                    texts_read.insert(name.id().node.to_string());
                }
                ExpKind::Iter(_, exp_iter) => {
                    texts_read.extend(
                        exp_iter
                            .vars
                            .iter()
                            .map(|var| var.name.id().node.to_string()),
                    );
                }
                _ => {}
            });
            exp_iter
                .vars
                .retain(|var| texts_read.contains(&var.name.id().node.to_string()));
            return;
        }
        // Move the calls among the arguments first, then the call itself
        walk::exp_children_mut(exp, &mut |exp_child| self.flatten(exp_child, hoisted));
        if is_call(&self.names_host, exp) {
            let typ = make::typ_of(exp);
            let name = Name::Bare(self.fresh.id("c"));
            let exp_var = make::name(&name, &typ);
            let exp_call = std::mem::replace(exp, exp_var.clone());
            self.stats.hoisted += 1;
            hoisted.push(Hoisted {
                prem: make::prem_let(exp_var, exp_call),
                vars_bind: vec![Var { name, typ, iters: Vec::new() }],
            });
        }
    }

    /// Flattens the arguments of a call that may stay, or else all of `exp`.
    fn flatten_top(&mut self, exp: &mut Exp, hoisted: &mut Vec<Hoisted>) {
        if is_call(&self.names_host, exp) {
            walk::exp_children_mut(exp, &mut |exp_child| self.flatten(exp_child, hoisted));
        } else {
            self.flatten(exp, hoisted);
        }
    }

    /// Repeats premises bound under an iteration over `vars`.
    ///
    /// Each premise iterates over `vars` and the variables bound before it;
    /// `vars` then also covers the new variables, for the expression or
    /// premise the calls came from.
    fn lift(inner: Vec<Hoisted>, iter: Iter, vars: &mut Vec<Var>, hoisted: &mut Vec<Hoisted>) {
        for Hoisted { prem, vars_bind } in inner {
            let prem_iter =
                PremIter { iter, vars_bound: vars.clone(), vars_bind: vars_bind.clone() };
            let prem_kind = PremKind::Iter(IterPrem { prem: Box::new(prem), prem_iter });
            vars.extend(vars_bind.iter().cloned());
            // The variables are bound one iteration outward from here
            let vars_bind = vars_bind
                .into_iter()
                .map(|mut var| {
                    var.iters.push(iter);
                    var
                })
                .collect();
            hoisted
                .push(Hoisted { prem: phrase!(node: prem_kind, span: Span::default()), vars_bind });
        }
    }

    /// Flattens the expressions a premise evaluates.
    fn flatten_prem(&mut self, prem: &mut Prem) -> Vec<Hoisted> {
        let mut hoisted = Vec::new();
        match &mut prem.node {
            PremKind::Rule(prem) => {
                for exp in prem.not_exp.args_mut() {
                    self.flatten(exp, &mut hoisted);
                }
            }
            PremKind::IfHold(prem) => {
                for exp in prem.not_exp.args_mut() {
                    self.flatten(exp, &mut hoisted);
                }
            }
            PremKind::IfNotHold(prem) => {
                for exp in prem.not_exp.args_mut() {
                    self.flatten(exp, &mut hoisted);
                }
            }
            PremKind::If(prem) => self.flatten_top(&mut prem.exp, &mut hoisted),
            PremKind::Let(prem) => self.flatten_top(&mut prem.exp_r, &mut hoisted),
            PremKind::Iter(prem) => {
                let inner = self.flatten_prem(&mut prem.prem);
                self.stats.hoisted_iterated += inner.len();
                let prem_iter = &mut prem.prem_iter;
                Self::lift(inner, prem_iter.iter, &mut prem_iter.vars_bound, &mut hoisted);
            }
            PremKind::Debug(_) => {}
        }
        hoisted
    }

    /// Flattens the premises and outputs of a unit.
    fn flatten_unit(&mut self, unit: &mut walk::Unit<'_>) {
        let mut hoisted_all = Vec::new();
        // Put each premise after the calls moved out of it
        for mut prem in std::mem::take(unit.prems) {
            hoisted_all.extend(self.flatten_prem(&mut prem));
            unit.prems.extend(
                hoisted_all
                    .drain(..)
                    .map(|hoisted| Self::declare(unit.vars_local, hoisted)),
            );
            unit.prems.push(prem);
        }
        // The outputs are evaluated after every premise
        for exp in &mut unit.outputs {
            self.flatten(exp, &mut hoisted_all);
        }
        unit.prems.extend(
            hoisted_all
                .drain(..)
                .map(|hoisted| Self::declare(unit.vars_local, hoisted)),
        );
    }

    /// Declares the variables of a moved call and returns its premise.
    fn declare(vars_local: &mut Vec<VarPrem>, hoisted: Hoisted) -> Prem {
        for var in hoisted.vars_bind {
            vars_local.push(VarPrem { id: var.name.id().clone(), typ: var.typ });
        }
        hoisted.prem
    }
}

/// Moves every nested call of a specification function into a premise.
pub fn apply(mut spec: Spec) -> (Spec, Stats) {
    let mut ctx = Context {
        names_host: names_host(&spec),
        fresh: make::Fresh::new(&mut spec),
        stats: Stats::default(),
    };
    walk::spec_units(&mut spec, &mut |mut unit| ctx.flatten_unit(&mut unit));
    (spec, ctx.stats)
}

// == Check

/// Counts the specification calls nested in `exp`, itself included.
fn count(names_host: &HashSet<String>, exp: &Exp) -> usize {
    let mut total = 0;
    walk::visit_exp(exp, &mut |exp| total += usize::from(is_call(names_host, exp)));
    total
}

/// Counts the specification calls in `exp` other than `exp` itself.
fn count_top(names_host: &HashSet<String>, exp: &Exp) -> usize {
    count(names_host, exp) - usize::from(is_call(names_host, exp))
}

/// Counts the specification calls a premise holds outside the allowed places.
fn count_prem(names_host: &HashSet<String>, prem: &Prem) -> usize {
    match &prem.node {
        PremKind::If(prem) => count_top(names_host, &prem.exp),
        PremKind::Let(prem) => count(names_host, &prem.exp_l) + count_top(names_host, &prem.exp_r),
        PremKind::Iter(prem) => count_prem(names_host, &prem.prem),
        PremKind::Rule(_) | PremKind::IfHold(_) | PremKind::IfNotHold(_) | PremKind::Debug(_) => {
            let mut total = 0;
            walk::prem_exps(prem, &mut |exp| total += count(names_host, exp));
            total
        }
    }
}

/// Counts the calls of specification functions that are not
/// the whole condition of an `if` or the whole right side of a `let`.
pub fn nested(spec: &mut Spec) -> usize {
    let names_host = names_host(spec);
    let mut total = 0;
    walk::spec_units(spec, &mut |unit| {
        total += unit
            .inputs
            .iter()
            .map(|exp| count(&names_host, exp))
            .sum::<usize>();
        total += unit
            .prems
            .iter()
            .map(|prem| count_prem(&names_host, prem))
            .sum::<usize>();
        total += unit
            .outputs
            .iter()
            .map(|exp| count(&names_host, exp))
            .sum::<usize>();
    });
    total
}
