//! Traversal helpers over source AL shared by the Lean-preparation passes
//!
//! `exp_children_mut` and `exp_children` enumerate the direct subexpressions
//! of an expression, including call arguments and update paths;
//! `visit_exp` walks an expression in preorder.
//! `prem_exps_mut` and `prem_exps` enumerate the expressions a premise holds,
//! and `Unit` views a rule path, clause, or table row as
//! inputs, premises, and outputs so a pass can treat them alike.

use crate::lang::al::ast::*;

// == Expressions

/// Calls `visit` on each direct subexpression of a path, for rewriting.
fn path_children_mut(path: &mut Path, visit: &mut dyn FnMut(&mut Exp)) {
    match &mut path.node {
        PathKind::Root => {}
        PathKind::Idx(path, exp) => {
            path_children_mut(path, visit);
            visit(exp);
        }
        PathKind::Slice(path, exp_l, exp_r) => {
            path_children_mut(path, visit);
            visit(exp_l);
            visit(exp_r);
        }
        PathKind::Dot(path, _) => path_children_mut(path, visit),
    }
}

/// Calls `visit` on each direct subexpression of `exp`, for rewriting.
pub fn exp_children_mut(exp: &mut Exp, visit: &mut dyn FnMut(&mut Exp)) {
    match &mut exp.node {
        ExpKind::Bool(_) | ExpKind::Num(_) | ExpKind::Text(_) | ExpKind::Name(_) => {}
        ExpKind::Un(_, _, exp)
        | ExpKind::UpCast(_, exp)
        | ExpKind::DownCast(_, exp)
        | ExpKind::Sub(exp, _)
        | ExpKind::Match(exp, _)
        | ExpKind::Len(exp)
        | ExpKind::Dot(exp, _)
        | ExpKind::Iter(exp, _) => visit(exp),
        ExpKind::Bin(_, _, exp_l, exp_r)
        | ExpKind::Cmp(_, _, exp_l, exp_r)
        | ExpKind::Cons(exp_l, exp_r)
        | ExpKind::Cat(exp_l, exp_r)
        | ExpKind::Mem(exp_l, exp_r)
        | ExpKind::Idx(exp_l, exp_r) => {
            visit(exp_l);
            visit(exp_r);
        }
        ExpKind::Tuple(exps) | ExpKind::List(exps) => exps.iter_mut().for_each(visit),
        ExpKind::Case(not_exp) => not_exp.args_mut().iter_mut().for_each(visit),
        ExpKind::Str(fields) => fields.iter_mut().for_each(|field| visit(&mut field.exp)),
        ExpKind::Opt(exp_opt) => {
            if let Some(exp) = exp_opt {
                visit(exp);
            }
        }
        ExpKind::Slice(exp_base, exp_idx, exp_len) => {
            visit(exp_base);
            visit(exp_idx);
            visit(exp_len);
        }
        ExpKind::Upd(exp_base, path, exp_field) => {
            visit(exp_base);
            path_children_mut(path, visit);
            visit(exp_field);
        }
        ExpKind::Call(_, _, args) => {
            for arg in args {
                if let ArgKind::Exp(exp) = &mut arg.node {
                    visit(exp);
                }
            }
        }
    }
}

/// Calls `visit` on each direct subexpression of a path.
fn path_children<'a>(path: &'a Path, visit: &mut dyn FnMut(&'a Exp)) {
    match &path.node {
        PathKind::Root => {}
        PathKind::Idx(path, exp) => {
            path_children(path, visit);
            visit(exp);
        }
        PathKind::Slice(path, exp_l, exp_r) => {
            path_children(path, visit);
            visit(exp_l);
            visit(exp_r);
        }
        PathKind::Dot(path, _) => path_children(path, visit),
    }
}

/// Calls `visit` on each direct subexpression of `exp`.
pub fn exp_children<'a>(exp: &'a Exp, visit: &mut dyn FnMut(&'a Exp)) {
    match &exp.node {
        ExpKind::Bool(_) | ExpKind::Num(_) | ExpKind::Text(_) | ExpKind::Name(_) => {}
        ExpKind::Un(_, _, exp)
        | ExpKind::UpCast(_, exp)
        | ExpKind::DownCast(_, exp)
        | ExpKind::Sub(exp, _)
        | ExpKind::Match(exp, _)
        | ExpKind::Len(exp)
        | ExpKind::Dot(exp, _)
        | ExpKind::Iter(exp, _) => visit(exp),
        ExpKind::Bin(_, _, exp_l, exp_r)
        | ExpKind::Cmp(_, _, exp_l, exp_r)
        | ExpKind::Cons(exp_l, exp_r)
        | ExpKind::Cat(exp_l, exp_r)
        | ExpKind::Mem(exp_l, exp_r)
        | ExpKind::Idx(exp_l, exp_r) => {
            visit(exp_l);
            visit(exp_r);
        }
        ExpKind::Tuple(exps) | ExpKind::List(exps) => exps.iter().for_each(visit),
        ExpKind::Case(not_exp) => not_exp.args().iter().for_each(visit),
        ExpKind::Str(fields) => fields.iter().for_each(|field| visit(&field.exp)),
        ExpKind::Opt(exp_opt) => {
            if let Some(exp) = exp_opt {
                visit(exp);
            }
        }
        ExpKind::Slice(exp_base, exp_idx, exp_len) => {
            visit(exp_base);
            visit(exp_idx);
            visit(exp_len);
        }
        ExpKind::Upd(exp_base, path, exp_field) => {
            visit(exp_base);
            path_children(path, visit);
            visit(exp_field);
        }
        ExpKind::Call(_, _, args) => {
            for arg in args {
                if let ArgKind::Exp(exp) = &arg.node {
                    visit(exp);
                }
            }
        }
    }
}

/// Visits `exp` and every expression nested in it, parents first.
pub fn visit_exp<'a>(exp: &'a Exp, visit: &mut dyn FnMut(&'a Exp)) {
    visit(exp);
    exp_children(exp, &mut |exp_child| visit_exp(exp_child, visit));
}

// == Premises

/// Calls `visit` on each expression a premise holds, entering iterations.
pub fn prem_exps<'a>(prem: &'a Prem, visit: &mut dyn FnMut(&'a Exp)) {
    match &prem.node {
        PremKind::Rule(prem) => prem.not_exp.args().iter().for_each(visit),
        PremKind::IfHold(prem) => prem.not_exp.args().iter().for_each(visit),
        PremKind::IfNotHold(prem) => prem.not_exp.args().iter().for_each(visit),
        PremKind::If(prem) => visit(&prem.exp),
        PremKind::Debug(prem) => visit(&prem.exp),
        PremKind::Let(prem) => {
            visit(&prem.exp_l);
            visit(&prem.exp_r);
        }
        PremKind::Iter(prem) => prem_exps(&prem.prem, visit),
    }
}

/// Calls `visit` on each expression a premise holds, for rewriting.
pub fn prem_exps_mut(prem: &mut Prem, visit: &mut dyn FnMut(&mut Exp)) {
    match &mut prem.node {
        PremKind::Rule(prem) => prem.not_exp.args_mut().iter_mut().for_each(visit),
        PremKind::IfHold(prem) => prem.not_exp.args_mut().iter_mut().for_each(visit),
        PremKind::IfNotHold(prem) => prem.not_exp.args_mut().iter_mut().for_each(visit),
        PremKind::If(prem) => visit(&mut prem.exp),
        PremKind::Debug(prem) => visit(&mut prem.exp),
        PremKind::Let(prem) => {
            visit(&mut prem.exp_l);
            visit(&mut prem.exp_r);
        }
        PremKind::Iter(prem) => prem_exps_mut(&mut prem.prem, visit),
    }
}

// == Units

/// One list of premises with the expressions around it.
///
/// A rule group contributes its match, with inputs and no outputs,
/// and then each path, with outputs and no inputs.
pub struct Unit<'a> {
    /// Variables the unit declares; a rule group's match and paths share them.
    pub vars_local: &'a mut Vec<VarPrem>,
    /// Input patterns, which bind.
    pub inputs: Vec<&'a mut Exp>,
    pub prems: &'a mut Vec<Prem>,
    /// Output expressions, which only read.
    pub outputs: Vec<&'a mut Exp>,
}

/// The argument expressions of a clause or row, skipping function names.
fn args_exps(args: &mut [Arg]) -> Vec<&mut Exp> {
    args.iter_mut()
        .filter_map(|arg| match &mut arg.node {
            ArgKind::Exp(exp) => Some(&mut **exp),
            ArgKind::Def(_) => None,
        })
        .collect()
}

/// Calls `visit` on every unit of a definition, in source order.
pub fn def_units(def: &mut Def, visit: &mut dyn FnMut(Unit<'_>)) {
    match &mut def.node {
        DefKind::Typ(_) | DefKind::Var(_) => {}
        DefKind::Rel(RelDef::Extern(_)) => {}
        DefKind::Rel(RelDef::Defined(rel)) => {
            for group in &mut rel.rule_groups {
                let group = &mut group.node;
                // Reborrow the declarations for the match and then each path
                visit(Unit {
                    vars_local: &mut group.vars_local,
                    inputs: group.rule_match.exps_input.iter_mut().collect(),
                    prems: &mut group.rule_match.prems,
                    outputs: Vec::new(),
                });
                for path in &mut group.rule_paths {
                    visit(Unit {
                        vars_local: &mut group.vars_local,
                        inputs: Vec::new(),
                        prems: &mut path.prems,
                        outputs: path.res.iter_mut().collect(),
                    });
                }
            }
            if let Some(group) = &mut rel.else_group {
                let group = &mut group.node;
                visit(Unit {
                    vars_local: &mut group.vars_local,
                    inputs: group.rule_match.exps_input.iter_mut().collect(),
                    prems: &mut group.rule_match.prems,
                    outputs: Vec::new(),
                });
                visit(Unit {
                    vars_local: &mut group.vars_local,
                    inputs: Vec::new(),
                    prems: &mut group.rule_path.prems,
                    outputs: group.rule_path.res.iter_mut().collect(),
                });
            }
        }
        DefKind::MetaFunc(MetaFuncDef::Extern(_) | MetaFuncDef::Builtin(_)) => {}
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
            let mut vars_local = Vec::new();
            for row in &mut func.table_rows {
                visit(Unit {
                    vars_local: &mut vars_local,
                    inputs: args_exps(&mut row.node.args),
                    prems: &mut row.node.prems,
                    outputs: vec![&mut row.node.ret],
                });
            }
        }
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => {
            for clause in &mut func.clauses {
                let clause = &mut clause.node;
                visit(Unit {
                    vars_local: &mut clause.vars_local,
                    inputs: args_exps(&mut clause.args),
                    prems: &mut clause.prems,
                    outputs: vec![&mut clause.ret],
                });
            }
            if let Some(clause) = &mut func.else_clause {
                let clause = &mut clause.node.clause;
                visit(Unit {
                    vars_local: &mut clause.vars_local,
                    inputs: args_exps(&mut clause.args),
                    prems: &mut clause.prems,
                    outputs: vec![&mut clause.ret],
                });
            }
        }
    }
}

/// Calls `visit` on every unit of a specification, in source order.
pub fn spec_units(spec: &mut Spec, visit: &mut dyn FnMut(Unit<'_>)) {
    for module in spec {
        for def in &mut module.defs {
            def_units(def, visit);
        }
    }
}

/// Calls `visit` on every expression of a unit: inputs, premises, outputs.
pub fn unit_exps(unit: &mut Unit<'_>, visit: &mut dyn FnMut(&mut Exp)) {
    unit.inputs.iter_mut().for_each(|exp| visit(exp));
    unit.prems
        .iter_mut()
        .for_each(|prem| prem_exps_mut(prem, visit));
    unit.outputs.iter_mut().for_each(|exp| visit(exp));
}
