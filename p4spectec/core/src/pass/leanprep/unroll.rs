//! Pass 3: iterated premises as recursion over the lists
//!
//! An iterated premise that invokes a relation or a specification function
//! becomes one premise on a generated helper with a rule for the empty
//! list and a rule for a head and a tail:
//!
//! ```text
//! -- (Rel: x : y)*{x <- x*, y -> y*}      -- Rel_list: x* : y*
//!
//! rule Rel_list/nil:   eps : eps
//! rule Rel_list/cons:  x :: t : y :: r
//!   -- Rel: x : y
//!   -- Rel_list: t : r
//! ```
//!
//! A premise that invokes a relation gets a helper relation;
//! an `if` or `let` on a function call gets a helper function.
//! Variables the premise reads without iterating become helper inputs.
//! `apply` rewrites a specification; `iterated` counts what is left.

use std::collections::HashSet;

use crate::lang::{al::ast::*, common::source::Span, data::typ, il::ast::ListPattern};

use crate::phrase;

use super::util::{make, walk};
use super::{flatten, hint};

// == Variables

/// The text of a variable name, which identifies it whatever its span.
pub(super) fn text_name(name: &Name) -> String {
    match name {
        Name::Qualified(qid) => flatten::text_qid(qid),
        Name::Bare(id) => id.node.to_string(),
    }
}

/// Whether two variables are the same name at the same iteration depth.
fn is_same(var_l: &Var, var_r: &Var) -> bool {
    text_name(&var_l.name) == text_name(&var_r.name) && var_l.iters == var_r.iters
}

/// Adds a variable unless it is bound or already listed.
fn add(vars: &mut Vec<Var>, vars_bound: &[Var], var: Var) {
    if !vars_bound
        .iter()
        .chain(vars.iter())
        .any(|var_seen| is_same(var_seen, &var))
    {
        vars.push(var);
    }
}

/// The same variable one iteration outward.
pub(super) fn outer(var: &Var, iter: Iter) -> Var {
    let mut var = var.clone();
    var.iters.push(iter);
    var
}

/// Collects the variables an expression mentions, each at the depth it is read.
///
/// `x` inside `x*{x <- x*}` counts as `x*`, the variable the iteration consumes.
fn vars_exp(exp: &Exp, vars_bound: &mut Vec<Var>, vars: &mut Vec<Var>) {
    match &exp.node {
        // A name outside every iteration over it
        ExpKind::Name(name) => {
            let var = Var { name: name.clone(), typ: make::typ_of(exp), iters: Vec::new() };
            add(vars, vars_bound, var);
        }
        // An iteration reads its variables one iteration outward
        ExpKind::Iter(exp_body, exp_iter) => {
            for var in &exp_iter.vars {
                add(vars, vars_bound, outer(var, exp_iter.iter));
            }
            let len = vars_bound.len();
            vars_bound.extend(exp_iter.vars.iter().cloned());
            vars_exp(exp_body, vars_bound, vars);
            vars_bound.truncate(len);
        }
        _ => walk::exp_children(exp, &mut |exp_child| vars_exp(exp_child, vars_bound, vars)),
    }
}

/// Collects the variables a premise mentions, bound and binding alike.
pub(super) fn vars_prem(prem: &Prem, vars_bound: &mut Vec<Var>, vars: &mut Vec<Var>) {
    match &prem.node {
        PremKind::Iter(prem) => {
            let PremIter { iter, vars_bound: vars_read, vars_bind } = &prem.prem_iter;
            for var in vars_read.iter().chain(vars_bind) {
                add(vars, vars_bound, outer(var, *iter));
            }
            let len = vars_bound.len();
            vars_bound.extend(vars_read.iter().chain(vars_bind).cloned());
            vars_prem(&prem.prem, vars_bound, vars);
            vars_bound.truncate(len);
        }
        _ => walk::prem_exps(prem, &mut |exp| vars_exp(exp, vars_bound, vars)),
    }
}

/// The type of a variable with its iterations.
fn typ_whole(var: &Var) -> Typ {
    typ::make::iterate(var.typ.clone(), &var.iters)
}

/// The expression that reads or binds a variable with all its iterations.
pub(super) fn exp_whole(var: &Var) -> Exp {
    let mut exp = make::name(&var.name, &var.typ);
    for (idx, iter) in var.iters.iter().enumerate() {
        let var_inner =
            Var { name: var.name.clone(), typ: var.typ.clone(), iters: var.iters[..idx].to_vec() };
        let typ = typ::make::iter(make::typ_of(&exp), *iter);
        let exp_iter = ExpIter { iter: *iter, vars: vec![var_inner] };
        exp = make::exp(ExpKind::Iter(Box::new(exp), exp_iter), &typ);
    }
    exp
}

// == Premise classes

/// Whether a premise invokes a relation or a specification function.
pub(super) fn is_invoking(names_host: &HashSet<String>, prem: &Prem) -> bool {
    match &prem.node {
        PremKind::Rule(_) | PremKind::IfHold(_) | PremKind::IfNotHold(_) => true,
        PremKind::If(_) | PremKind::Let(_) => {
            let mut is_found = false;
            walk::prem_exps(prem, &mut |exp| {
                walk::visit_exp(exp, &mut |exp| is_found |= flatten::is_call(names_host, exp));
            });
            is_found
        }
        PremKind::Iter(prem) => is_invoking(names_host, &prem.prem),
        PremKind::Debug(_) => false,
    }
}

/// Whether a premise needs a function the helper could not be given:
/// a function parameter of the enclosing definition.
fn is_higher_order(prem: &Prem) -> bool {
    let mut is_found = false;
    walk::prem_exps(prem, &mut |exp| {
        walk::visit_exp(exp, &mut |exp| {
            if let ExpKind::Call(name, _, args) = &exp.node {
                is_found |= matches!(name, Name::Bare(_));
                is_found |= args
                    .iter()
                    .any(|arg| matches!(&arg.node, ArgKind::Def(Name::Bare(_))));
            }
        });
    });
    is_found
}

/// The name of the relation or function a premise invokes at its top.
fn text_invoked(prem: &Prem) -> Option<String> {
    let exp = match &prem.node {
        PremKind::Rule(prem) => return Some(prem.qid.id.node.to_string()),
        PremKind::IfHold(prem) => return Some(prem.qid.id.node.to_string()),
        PremKind::IfNotHold(prem) => return Some(prem.qid.id.node.to_string()),
        PremKind::If(prem) => &prem.exp,
        PremKind::Let(prem) => &prem.exp_r,
        PremKind::Iter(_) | PremKind::Debug(_) => return None,
    };
    match &exp.node {
        ExpKind::Call(name, _, _) => Some(name.id().node.to_string()),
        _ => None,
    }
}

// == Rewrite

/// What pass 3 did, for the notes.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Helper relations generated, each with two rules.
    pub rels: usize,
    /// Helper functions generated, each with two clauses.
    pub funcs: usize,
    /// Iterated premises left because they repeat over an option.
    pub left_opt: usize,
    /// Iterated premises left because no bound list drives the repetition.
    pub left_unbound: usize,
    /// Relation premises left inside a function with type parameters,
    /// which a relation cannot take.
    pub left_generic: usize,
    /// Iterated premises left because they use a function parameter.
    pub left_higher_order: usize,
}

/// The state of pass 3 over one specification.
struct Context {
    names_host: HashSet<String>,
    fresh: make::Fresh,
    names: make::Names,
    /// Type parameters of the function being rewritten.
    tparams: Vec<TParam>,
    defs: Vec<Def>,
    stats: Stats,
}

/// The pieces of a helper's two rules or clauses.
pub(super) struct Helper {
    /// Inputs of both the definition and the recursive invocation.
    pub(super) exps_input: Vec<Exp>,
    pub(super) typs_input: Vec<Typ>,
    /// Premises that take the inputs apart when every list is empty.
    pub(super) prems_nil: Vec<Prem>,
    /// Premises that take the inputs apart into heads and tails.
    pub(super) prems_cons: Vec<Prem>,
    /// Inputs of the recursive invocation on the tails.
    pub(super) exps_rec: Vec<Exp>,
    pub(super) typs_output: Vec<Typ>,
    pub(super) exps_output_nil: Vec<Exp>,
    /// Variables the recursive invocation binds.
    pub(super) exps_output_rec: Vec<Exp>,
    pub(super) exps_output_cons: Vec<Exp>,
}

impl Helper {
    /// Lays out the inputs and outputs of a helper for one iterated premise.
    pub(super) fn new(
        fresh: &mut make::Fresh,
        vars_param: &[Var],
        vars_bound: &[Var],
        vars_bind: &[Var],
    ) -> Helper {
        let mut fresh = |base: &str, typ: &Typ| make::name(&Name::Bare(fresh.id(base)), typ);
        let mut helper = Helper {
            exps_input: Vec::new(),
            typs_input: Vec::new(),
            prems_nil: Vec::new(),
            prems_cons: Vec::new(),
            exps_rec: Vec::new(),
            typs_output: Vec::new(),
            exps_output_nil: Vec::new(),
            exps_output_rec: Vec::new(),
            exps_output_cons: Vec::new(),
        };
        // A variable read without iterating is passed through unchanged
        for var in vars_param {
            let typ = typ_whole(var);
            let exp_param = if var.iters.is_empty() {
                make::name(&var.name, &var.typ)
            } else {
                let exp_param = fresh("p", &typ);
                helper
                    .prems_cons
                    .push(make::prem_let(exp_whole(var), exp_param.clone()));
                exp_param
            };
            helper.exps_input.push(exp_param.clone());
            helper.exps_rec.push(exp_param);
            helper.typs_input.push(typ);
        }
        // An iterated variable arrives as a list: empty, or its head and a tail
        for var in vars_bound {
            let typ = typ::make::list(typ_whole(var));
            let exp_list = fresh("l", &typ);
            let exp_tail = fresh("t", &typ);
            helper.prems_nil.push(make::prem_if(make::matches(
                exp_list.clone(),
                Pattern::List(ListPattern::Nil),
            )));
            helper.prems_cons.push(make::prem_if(make::matches(
                exp_list.clone(),
                Pattern::List(ListPattern::Cons),
            )));
            helper.prems_cons.push(make::prem_let(
                make::cons(exp_whole(var), exp_tail.clone(), &typ),
                exp_list.clone(),
            ));
            helper.exps_input.push(exp_list);
            helper.exps_rec.push(exp_tail);
            helper.typs_input.push(typ);
        }
        // A bound variable leaves as a list: empty, or its value and the rest
        for var in vars_bind {
            let typ = typ::make::list(typ_whole(var));
            let exp_rest = fresh("r", &typ);
            helper
                .exps_output_nil
                .push(make::exp(ExpKind::List(Vec::new()), &typ));
            helper
                .exps_output_cons
                .push(make::cons(exp_whole(var), exp_rest.clone(), &typ));
            helper.exps_output_rec.push(exp_rest);
            helper.typs_output.push(typ);
        }
        helper
    }
}

impl Context {
    /// A helper name after the definition the premise invokes.
    fn qid_helper(&mut self, prem: &Prem) -> QId {
        let base = text_invoked(prem).unwrap_or_else(|| "iter".into());
        self.names.qid(&format!("{base}_list"))
    }

    /// Generates a helper relation and returns the premise that invokes it.
    fn unroll_rel(
        &mut self,
        prem: Prem,
        helper: Helper,
        exps_site_input: Vec<Exp>,
        exps_site_output: Vec<Exp>,
    ) -> Prem {
        let qid = self.qid_helper(&prem);
        let count_input = helper.typs_input.len();
        let count = count_input + helper.typs_output.len();
        let notation = make::Notation::new(qid, count_input, count);
        let prem_rec = notation.invoke(helper.exps_rec, helper.exps_output_rec);
        let rule_groups = vec![
            make::Notation::group(
                "nil",
                helper.exps_input.clone(),
                helper.prems_nil,
                Vec::new(),
                helper.exps_output_nil,
            ),
            make::Notation::group(
                "cons",
                helper.exps_input,
                helper.prems_cons,
                vec![prem, prem_rec],
                helper.exps_output_cons,
            ),
        ];
        let typs = helper
            .typs_input
            .into_iter()
            .chain(helper.typs_output)
            .collect();
        self.defs.push(notation.rel(typs, rule_groups));
        self.stats.rels += 1;
        notation.invoke(exps_site_input, exps_site_output)
    }

    /// Generates a helper function and returns the premise that invokes it.
    ///
    /// The function returns the bound lists: `true` for none,
    /// the list for one, and a tuple for more.
    fn unroll_func(
        &mut self,
        prem: Prem,
        helper: Helper,
        exps_site_input: Vec<Exp>,
        exps_site_output: Vec<Exp>,
    ) -> Prem {
        let qid = self.qid_helper(&prem);
        let typ_ret = match helper.typs_output.as_slice() {
            [] => typ::make::bool(),
            [typ] => typ.clone(),
            typs => typ::make::tuple(typs.to_vec()),
        };
        // The helper takes the type parameters of the function it serves
        let targs: Vec<Targ> = self
            .tparams
            .iter()
            .map(|tparam| typ::make::var(Name::Bare(tparam.clone()), Vec::new()))
            .collect();
        // Packs the outputs the way the function returns them
        let pack = |mut exps: Vec<Exp>| match exps.len() {
            0 => None,
            1 => exps.pop(),
            _ => Some(make::exp(ExpKind::Tuple(exps), &typ_ret)),
        };
        // An `if` on the call, or a `let` that binds what it returns
        let invoke = |exps_input: Vec<Exp>, exps_output: Vec<Exp>| {
            let exp_call = make::call(&qid, targs.clone(), exps_input, &typ_ret);
            match pack(exps_output) {
                None => make::prem_if(exp_call),
                Some(exp_bound) => make::prem_let(exp_bound, exp_call),
            }
        };
        let prem_rec = invoke(helper.exps_rec, helper.exps_output_rec);
        let mut prems_cons = helper.prems_cons;
        prems_cons.extend([prem, prem_rec]);
        let ret_nil = pack(helper.exps_output_nil).unwrap_or_else(|| make::bool(true));
        let ret_cons = pack(helper.exps_output_cons).unwrap_or_else(|| make::bool(true));
        let clauses = vec![
            make::clause(helper.exps_input.clone(), helper.prems_nil, ret_nil),
            make::clause(helper.exps_input, prems_cons, ret_cons),
        ];
        self.defs.push(make::func(
            &qid,
            self.tparams.clone(),
            &helper.typs_input,
            &typ_ret,
            clauses,
        ));
        self.stats.funcs += 1;
        invoke(exps_site_input, exps_site_output)
    }

    /// Replaces an iterated premise by an invocation of a generated helper,
    /// or returns it unchanged when it is pure or cannot be unrolled.
    fn unroll(&mut self, prem_iter: IterPrem, span: Span) -> Prem {
        let IterPrem { prem, prem_iter: PremIter { iter, vars_bound, vars_bind } } = prem_iter;
        let keep = |prem: Box<Prem>, vars_bound, vars_bind| {
            let prem_iter = PremIter { iter, vars_bound, vars_bind };
            phrase!(node: PremKind::Iter(IterPrem { prem, prem_iter }), span: span)
        };
        // A pure condition stays iterated
        if !is_invoking(&self.names_host, &prem) {
            return keep(prem, vars_bound, vars_bind);
        }
        let is_rel =
            matches!(&prem.node, PremKind::Rule(_) | PremKind::IfHold(_) | PremKind::IfNotHold(_));
        // Recursion needs a list to recur on and a helper that can be closed
        let left = if iter != Iter::List {
            Some(&mut self.stats.left_opt)
        } else if vars_bound.is_empty() {
            Some(&mut self.stats.left_unbound)
        } else if !self.tparams.is_empty() && is_rel {
            Some(&mut self.stats.left_generic)
        } else if is_higher_order(&prem) {
            Some(&mut self.stats.left_higher_order)
        } else {
            None
        };
        if let Some(left) = left {
            *left += 1;
            return keep(prem, vars_bound, vars_bind);
        }
        // The other variables the premise mentions are read from outside
        let mut vars_param = Vec::new();
        let mut vars_inner: Vec<Var> = vars_bound.iter().chain(&vars_bind).cloned().collect();
        vars_prem(&prem, &mut vars_inner, &mut vars_param);
        let helper = Helper::new(&mut self.fresh, &vars_param, &vars_bound, &vars_bind);
        let exps_site_input = vars_param
            .iter()
            .map(exp_whole)
            .chain(
                vars_bound
                    .iter()
                    .map(|var| exp_whole(&outer(var, Iter::List))),
            )
            .collect();
        let exps_site_output = vars_bind
            .iter()
            .map(|var| exp_whole(&outer(var, Iter::List)))
            .collect();
        if is_rel {
            self.unroll_rel(*prem, helper, exps_site_input, exps_site_output)
        } else {
            self.unroll_func(*prem, helper, exps_site_input, exps_site_output)
        }
    }

    /// Unrolls the iterations of a premise, innermost first.
    fn rewrite_prem(&mut self, prem: Prem) -> Prem {
        let Prem { node, span, .. } = prem;
        match node {
            PremKind::Iter(mut prem_iter) => {
                *prem_iter.prem = self.rewrite_prem(*prem_iter.prem);
                self.unroll(prem_iter, span)
            }
            node => phrase!(node: node, span: span),
        }
    }
}

/// Replaces every iterated premise that invokes a relation or function.
pub fn apply(mut spec: Spec) -> (Spec, Stats) {
    let mut ctx = Context {
        names_host: flatten::names_host(&spec),
        fresh: make::Fresh::new(&mut spec),
        names: make::Names::new(&spec),
        tparams: Vec::new(),
        defs: Vec::new(),
        stats: Stats::default(),
    };
    for def in spec.iter_mut().flat_map(|module| &mut module.defs) {
        ctx.tparams = match &def.node {
            DefKind::MetaFunc(MetaFuncDef::Defined(func)) => func.tparams.clone(),
            _ => Vec::new(),
        };
        let count_defs = ctx.defs.len();
        walk::def_units(def, &mut |unit| {
            let prems = std::mem::take(unit.prems);
            unit.prems
                .extend(prems.into_iter().map(|prem| ctx.rewrite_prem(prem)));
        });
        // Generate each new helper for the targets of the definition it serves
        let hints = hint::targets(def);
        for def_helper in &mut ctx.defs[count_defs..] {
            hint::inherit(def_helper, &hints);
        }
    }
    // Keep the generated definitions with those of the earlier passes
    make::append(&mut spec, ctx.defs);
    (spec, ctx.stats)
}

// == Check

/// Counts the iterations of a premise over a relation or function invocation.
fn count_prem(names_host: &HashSet<String>, prem: &Prem) -> usize {
    match &prem.node {
        PremKind::Iter(prem) => {
            usize::from(is_invoking(names_host, &prem.prem)) + count_prem(names_host, &prem.prem)
        }
        _ => 0,
    }
}

/// Counts the iterated premises that invoke a relation or a specification function.
pub fn iterated(spec: &mut Spec) -> usize {
    let names_host = flatten::names_host(spec);
    let mut total = 0;
    walk::spec_units(spec, &mut |unit| {
        total += unit
            .prems
            .iter()
            .map(|prem| count_prem(&names_host, prem))
            .sum::<usize>();
    });
    total
}
