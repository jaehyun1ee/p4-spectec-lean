//! Invariant checkers of the Lean-preparation passes
//!
//! Each checker scans source AL and counts violations of one pass's invariant;
//! a pass is done when its checker returns zero.
//! `casts` also classifies each subtype test and cast by the shape of the
//! two types, which tells how many are plain variant inclusions.

use std::collections::BTreeMap;

use crate::lang::al::ast::*;

use crate::runtime::{envs::elab::TDEnv, ops::typ, typdef::TypeDef};

use crate::phrase;

use super::walk;

// == Type environment

/// Collects the type definitions of a specification.
pub fn tdenv(spec: &Spec) -> TDEnv {
    let mut tdenv = TDEnv::new();
    for def in spec.iter().flat_map(|module| &module.defs) {
        match &def.node {
            DefKind::Typ(TypDef::Extern(typ)) => {
                tdenv.insert(Name::Qualified(typ.qid.clone()), TypeDef::Extern);
            }
            DefKind::Typ(TypDef::Defined(typ)) => {
                let typdef = TypeDef::Defined(typ.tparams.clone(), Box::new(typ.def_typ.clone()));
                tdenv.insert(Name::Qualified(typ.qid.clone()), typdef);
            }
            _ => {}
        }
    }
    tdenv
}

// == Casts

/// Names the subtyping rule that relates two types, for the cast census.
pub fn classify_sub(tdenv: &TDEnv, typ_source: &Typ, typ_target: &Typ) -> String {
    let (Ok(typ_source), Ok(typ_target)) =
        (typ::expand_typ(tdenv, typ_source), typ::expand_typ(tdenv, typ_target))
    else {
        return "unknown".into();
    };
    if matches!(typ::equiv_typ(tdenv, &typ_source, &typ_target), Ok(true)) {
        return "equiv".into();
    }
    match (&typ_source.node, &typ_target.node) {
        (TypKind::Num(_), TypKind::Num(_)) => "num".into(),
        (TypKind::Var(..), TypKind::Var(..)) => "variant".into(),
        (TypKind::Tuple(typs_source), TypKind::Tuple(typs_target)) => {
            let classes: Vec<_> = typs_source
                .iter()
                .zip(typs_target)
                .map(|(typ_source, typ_target)| classify_sub(tdenv, typ_source, typ_target))
                .collect();
            format!("tuple({})", classes.join(","))
        }
        (TypKind::Iter(typ_source, iter_source), TypKind::Iter(typ_target, iter_target)) => {
            let class = classify_sub(tdenv, typ_source, typ_target);
            match (iter_source, iter_target) {
                (Iter::Opt, Iter::Opt) => format!("opt({class})"),
                (Iter::List, Iter::List) => format!("list({class})"),
                (Iter::Opt, Iter::List) => format!("opt-to-list({class})"),
                (Iter::List, Iter::Opt) => "other".into(),
            }
        }
        (_, TypKind::Iter(typ_target, iter)) => {
            let class = classify_sub(tdenv, &typ_source, typ_target);
            match iter {
                Iter::Opt => format!("lift-opt({class})"),
                Iter::List => format!("lift-list({class})"),
            }
        }
        _ => "other".into(),
    }
}

/// The type of an expression as a spanned type.
pub fn typ_of(exp: &Exp) -> Typ {
    phrase!(node: exp.note.as_ref().clone(), span: exp.span)
}

/// Counts subtype tests and casts by form and subtyping rule.
///
/// Signature expressions of rule matches and table rows are included.
pub fn casts(spec: &Spec) -> BTreeMap<String, usize> {
    let tdenv = tdenv(spec);
    let mut counts = BTreeMap::new();
    let mut count = |exp: &Exp| {
        let key = match &exp.node {
            ExpKind::UpCast(typ, exp_inner) => {
                format!("up:{}", classify_sub(&tdenv, &typ_of(exp_inner), typ))
            }
            ExpKind::DownCast(typ, exp_inner) => {
                format!("down:{}", classify_sub(&tdenv, typ, &typ_of(exp_inner)))
            }
            ExpKind::Sub(exp_inner, typ) => {
                format!("sub:{}", classify_sub(&tdenv, typ, &typ_of(exp_inner)))
            }
            _ => return,
        };
        *counts.entry(key).or_insert(0) += 1;
    };
    let mut spec = spec.clone();
    visit_spec_exps(&mut spec, &mut |exp| walk::visit_exp(exp, &mut count));
    counts
}

/// Calls `visit` on every top-level expression of a specification.
fn visit_spec_exps(spec: &mut Spec, visit: &mut dyn FnMut(&Exp)) {
    for def in spec.iter().flat_map(|module| &module.defs) {
        // Signatures are printed only, but still count as specification text
        match &def.node {
            DefKind::Rel(RelDef::Defined(rel)) => {
                let matches = rel
                    .rule_groups
                    .iter()
                    .map(|group| &group.node.rule_match)
                    .chain(rel.else_group.iter().map(|group| &group.node.rule_match));
                for rule_match in matches {
                    rule_match.exps_signature.iter().for_each(&mut *visit);
                }
            }
            DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
                for row in &func.table_rows {
                    row.node.exps_signature.iter().for_each(&mut *visit);
                }
            }
            _ => {}
        }
    }
    walk::spec_units(spec, &mut |mut unit| {
        walk::unit_exps(&mut unit, &mut |exp| visit(exp));
    });
}

/// The number of subtype tests and casts left, which pass 1 brings to zero.
pub fn count_casts(spec: &Spec) -> usize {
    casts(spec).values().sum()
}

// == Cast positions

/// Counts casts by where they sit and what they wrap, to plan pass 1.
pub fn cast_positions(spec: &Spec) -> BTreeMap<String, usize> {
    let tdenv = tdenv(spec);
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let inclusions = super::inclusion::Reprs::new(spec);
    counts.insert("unresolved foreign cases".into(), inclusions.unresolved);
    let (types, edges) = inclusions.counts();
    counts.insert(format!("including types: {types}, inclusions"), edges);
    let head = |typ: &Typ| match typ::expand_typ(&tdenv, typ).map(|typ| typ.node.clone()) {
        Ok(TypKind::Var(name, _)) => Some(name),
        _ => None,
    };
    let shape = |exp: &Exp| match &exp.node {
        ExpKind::Name(_) => "name",
        ExpKind::Iter(exp, _) if matches!(exp.node, ExpKind::Name(_)) => "name-iter",
        ExpKind::Iter(..) => "iter",
        ExpKind::Opt(_) => "opt",
        ExpKind::List(_) => "list",
        ExpKind::Case(_) => "case",
        ExpKind::Call(..) => "call",
        ExpKind::Tuple(_) => "tuple",
        _ => "other",
    };
    let mut spec = spec.clone();
    walk::spec_units(&mut spec, &mut |mut unit| {
        let mut bump = |key: String| *counts.entry(key).or_insert(0) += 1;
        // Record the casts at premise top level, where a pattern can replace them
        let mut tops: Vec<*const Exp> = Vec::new();
        for prem in unit.prems.iter() {
            let mut prem = prem;
            while let PremKind::Iter(prem_iter) = &prem.node {
                prem = &prem_iter.prem;
            }
            match &prem.node {
                PremKind::If(prem) if matches!(prem.exp.node, ExpKind::Sub(..)) => {
                    tops.push(&prem.exp);
                }
                PremKind::Let(prem) if matches!(prem.exp_r.node, ExpKind::DownCast(..)) => {
                    tops.push(&prem.exp_r);
                }
                _ => {}
            }
        }
        walk::unit_exps(&mut unit, &mut |exp| {
            walk::visit_exp(exp, &mut |exp| {
                let is_top = tops.contains(&(exp as *const Exp));
                match &exp.node {
                    ExpKind::UpCast(typ, exp_inner) => {
                        let class = classify_sub(&tdenv, &typ_of(exp_inner), typ);
                        if class == "variant" {
                            let path = head(&typ_of(exp_inner))
                                .and_then(|name_inner| inclusions.path(typ, &name_inner));
                            match path {
                                Some(path) => bump(format!("up variant path {}", path.len())),
                                None => bump(format!(
                                    "up variant undeclared {} -> {}",
                                    typ_of(exp_inner).to_string_bare(),
                                    typ.to_string_bare()
                                )),
                            }
                        } else if class != "num" {
                            bump(format!("up {class} of {}", shape(exp_inner)));
                        }
                    }
                    ExpKind::DownCast(typ, exp_inner) => {
                        let class = classify_sub(&tdenv, typ, &typ_of(exp_inner));
                        let place = if is_top { "let" } else { "nested" };
                        if class == "variant" {
                            let path = head(typ).and_then(|name_inner| {
                                inclusions.path(&typ_of(exp_inner), &name_inner)
                            });
                            match path {
                                Some(path) => {
                                    bump(format!("down variant {place} path {}", path.len()));
                                }
                                None => bump(format!(
                                    "down variant undeclared {} -> {}",
                                    typ_of(exp_inner).to_string_bare(),
                                    typ.to_string_bare()
                                )),
                            }
                        } else {
                            bump(format!("down {class} {place} of {}", shape(exp_inner)));
                        }
                    }
                    ExpKind::Sub(exp_inner, typ) => {
                        let class = classify_sub(&tdenv, typ, &typ_of(exp_inner));
                        let place = if is_top { "if" } else { "nested" };
                        bump(format!("sub {class} {place} of {}", shape(exp_inner)));
                    }
                    _ => {}
                }
            });
        });
    });
    counts
}
