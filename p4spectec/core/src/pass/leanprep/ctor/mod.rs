//! Pass 1: explicit constructors for included variant types
//!
//! `syntax type = baseType | TUPLE type*` becomes
//! `syntax type = _BASETYPE baseType | TUPLE type*`,
//! and every subtype test and cast becomes constructor syntax:
//! an upcast wraps in injection constructors,
//! `if t <: baseType` becomes `if t matches _BASETYPE %`, and
//! `let b = t as baseType` becomes `let _BASETYPE b = t`.
//! A cast that no declared inclusion explains, or one through a list,
//! option, or tuple, calls a generated conversion function with one clause
//! per alternative; numeric casts call the `nat_to_int` and `int_to_nat`
//! builtins, and `n <: nat` becomes `n >= 0`.

use std::{collections::HashMap, rc::Rc};

use num_bigint::BigInt;

use crate::lang::{
    al::ast::*,
    common::{prim::num, source::Span},
    data::{notation::tree, typ},
    el,
    traits::print::Print,
};

use crate::runtime::{
    envs::elab::TDEnv,
    ops::typ::{Theta, equiv_typ, expand_typ, subst_typ},
};

use crate::phrase;

use self::inclusion::{Ctor, Repr, Reprs};
use super::util::{check, make, walk};

pub(super) mod inclusion;

// == Names

pub use super::util::make::MODULE;
/// Names the hint that marks an injection constructor.
pub const HINT_INJECT: &str = "leanprep_inject";
/// Names the builtin that converts a natural to an integer.
pub const BUILTIN_NAT_TO_INT: &str = "nat_to_int";
/// Names the builtin that converts a non-negative integer to a natural.
pub const BUILTIN_INT_TO_NAT: &str = "int_to_nat";

/// A global name in the module of generated definitions.
fn qid_generated(text: &str) -> QId {
    QId::new(make::id(MODULE), make::id(text))
}

/// Turns a printed type into text usable inside an identifier.
fn mangle(typ: &Typ) -> String {
    typ.to_string_bare()
        .chars()
        .map(|c| match c {
            '*' => 's',
            '?' => 'o',
            c if c.is_ascii_alphanumeric() => c,
            _ => '_',
        })
        .collect()
}

// == Conversions

/// The three conversions a cast or subtype test needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Conv {
    /// Injects a value of a subtype into a supertype.
    Up,
    /// Projects a value of a supertype onto a subtype it belongs to.
    Down,
    /// Tests whether a value of a supertype belongs to a subtype.
    Sub,
}

impl Conv {
    fn prefix(self) -> &'static str {
        match self {
            Self::Up => "up",
            Self::Down => "down",
            Self::Sub => "sub",
        }
    }
}

/// What pass 1 generated, for the report.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    /// Variant types that gained injection constructors.
    pub types: usize,
    /// Injection constructors added.
    pub injections: usize,
    /// Conversion functions generated.
    pub funcs: usize,
    /// Clauses of the generated conversion functions.
    pub clauses: usize,
    /// Casts left in place because their types are not understood.
    pub unsupported: usize,
}

/// The state of pass 1 over one specification.
struct Context {
    /// Type definitions before the rewrite, for alias expansion.
    tdenv: TDEnv,
    reprs: Reprs,
    /// Generated conversion functions by conversion and printed types.
    qids_conv: HashMap<(Conv, String, String), QId>,
    defs: Vec<Def>,
    fresh: make::Fresh,
    uses_num: bool,
    stats: Stats,
}

impl Context {
    // - Fresh variables

    /// A variable of `typ` named after `base` that no definition uses.
    fn fresh(&mut self, base: &str, typ: &Typ) -> Exp {
        make::name(&Name::Bare(self.fresh.id(base)), typ)
    }

    // - Type queries

    /// Expands aliases, or returns `None` for a type that names a parameter.
    fn expand(&self, typ: &Typ) -> Option<Typ> {
        expand_typ(&self.tdenv, typ)
            .ok()
            .map(|typ| typ.into_owned())
    }

    /// The representation of a variant type and the substitution of its arguments.
    fn variant(&self, typ: &Typ) -> Option<(&Repr, Theta)> {
        let TypKind::Var(name, targs) = &typ.node else { return None };
        let repr = self.reprs.get(name)?;
        let theta = Theta::from_lists(&repr.tparams, targs).ok()?;
        Some((repr, theta))
    }

    /// Whether every, and whether any, flattened case of `typ_l` is one of `typ_r`.
    fn containment(&self, typ_l: &Typ, typ_r: &Typ) -> (bool, bool) {
        let (Some((repr_l, _)), Some((repr_r, _))) = (self.variant(typ_l), self.variant(typ_r))
        else {
            return (false, false);
        };
        let has = |typ_case: &TypCase| repr_r.has_flat(typ_case.not_typ.node.mixop());
        (repr_l.cases_flat.iter().all(has), repr_l.cases_flat.iter().any(has))
    }

    // - Construction through injections

    /// Wraps `exp` in the injection constructors of `steps`, innermost last.
    fn inject(exp: Exp, typ_outer: &Typ, steps: &[inclusion::Step]) -> Exp {
        let mut exp = exp;
        for (idx, step) in steps.iter().enumerate().rev() {
            // Each constructor builds the type one step outward
            let typ = if idx == 0 { typ_outer } else { &steps[idx - 1].typ };
            exp = make::case(&step.mixop, vec![exp], typ);
        }
        exp
    }

    /// Builds the flattened case `mixop` of `typ` through its alternatives.
    fn build(&self, typ: &Typ, mixop: &Rc<tree::Mixop>, args: Vec<Exp>) -> Option<Exp> {
        let (repr, theta) = self.variant(typ)?;
        for ctor in &repr.ctors {
            match ctor {
                // The type's own case takes the arguments directly
                Ctor::Own(typ_case) if typ_case.not_typ.node.mixop() == mixop => {
                    return Some(make::case(mixop, args, typ));
                }
                Ctor::Own(_) => {}
                // An included type builds the case and is then injected
                Ctor::Inj(injection) => {
                    let typ_inner = subst_typ(&|id| theta.get(id), &injection.typ).ok()?;
                    let has_case = self
                        .variant(&typ_inner)
                        .is_some_and(|(repr_inner, _)| repr_inner.has_flat(mixop));
                    if has_case {
                        let exp_inner = self.build(&typ_inner, mixop, args)?;
                        return Some(make::case(&injection.mixop, vec![exp_inner], typ));
                    }
                }
            }
        }
        None
    }

    // - Conversion expressions

    /// Converts `exp` to the supertype `typ_to`.
    fn up(&mut self, exp: Exp, typ_to: &Typ) -> Exp {
        self.convert(Conv::Up, exp, typ_to)
    }

    /// Converts `exp`, or tests it, against `typ_to`.
    ///
    /// Leaves the original cast in place when a type names a type parameter.
    fn convert(&mut self, conv: Conv, exp: Exp, typ_to: &Typ) -> Exp {
        let typ_from = make::typ_of(&exp);
        let (Some(typ_from_expanded), Some(typ_to_expanded)) =
            (self.expand(&typ_from), self.expand(typ_to))
        else {
            self.stats.unsupported += 1;
            return Self::cast(conv, exp, typ_to);
        };
        // Equivalent types need no conversion
        if matches!(equiv_typ(&self.tdenv, &typ_from_expanded, &typ_to_expanded), Ok(true)) {
            return match conv {
                Conv::Up | Conv::Down => exp,
                Conv::Sub => make::bool(true),
            };
        }
        match (&typ_from_expanded.node, &typ_to_expanded.node) {
            // Numbers convert through builtins, and test by sign
            (TypKind::Num(_), TypKind::Num(_)) => {
                self.uses_num = true;
                match conv {
                    Conv::Up => {
                        make::call(&qid_generated(BUILTIN_NAT_TO_INT), vec![], vec![exp], typ_to)
                    }
                    Conv::Down => {
                        make::call(&qid_generated(BUILTIN_INT_TO_NAT), vec![], vec![exp], typ_to)
                    }
                    Conv::Sub => {
                        let zero = make::exp(
                            ExpKind::Num(num::Number::Int(BigInt::from(0))),
                            &typ::make::int(),
                        );
                        let kind = ExpKind::Cmp(
                            CmpOp::Num(num::CmpOp::Ge),
                            OpTyp::Int,
                            Box::new(exp),
                            Box::new(zero),
                        );
                        make::exp(kind, &typ::make::bool())
                    }
                }
            }
            // Variants along declared inclusions use the constructors directly
            (TypKind::Var(name_from, _), TypKind::Var(name_to, _)) => {
                match conv {
                    Conv::Up => {
                        if let Some(steps) = self.reprs.path(&typ_to_expanded, name_from) {
                            return Self::inject(exp, typ_to, &steps);
                        }
                    }
                    Conv::Sub => {
                        let steps = self.reprs.path(&typ_from_expanded, name_to);
                        if let Some([step]) = steps.as_deref() {
                            return make::matches(exp, Pattern::Case(step.mixop.clone()));
                        }
                    }
                    Conv::Down => {}
                }
                self.call_conv(conv, exp, &typ_from_expanded, &typ_to_expanded, typ_to)
            }
            // Structural conversions go through generated functions
            (TypKind::Tuple(_), TypKind::Tuple(_)) | (TypKind::Iter(..), TypKind::Iter(..)) => {
                self.call_conv(conv, exp, &typ_from_expanded, &typ_to_expanded, typ_to)
            }
            _ => {
                self.stats.unsupported += 1;
                Self::cast(conv, exp, typ_to)
            }
        }
    }

    /// Rebuilds the original cast or subtype test.
    fn cast(conv: Conv, exp: Exp, typ_to: &Typ) -> Exp {
        match conv {
            Conv::Up => make::exp(ExpKind::UpCast(Box::new(typ_to.clone()), Box::new(exp)), typ_to),
            Conv::Down => {
                make::exp(ExpKind::DownCast(Box::new(typ_to.clone()), Box::new(exp)), typ_to)
            }
            Conv::Sub => {
                make::exp(ExpKind::Sub(Box::new(exp), Box::new(typ_to.clone())), &typ::make::bool())
            }
        }
    }

    /// Calls the conversion function between two expanded types.
    fn call_conv(
        &mut self,
        conv: Conv,
        exp: Exp,
        typ_from: &Typ,
        typ_to: &Typ,
        typ_result: &Typ,
    ) -> Exp {
        let qid = self.conv_func(conv, typ_from, typ_to);
        let typ_ret = match conv {
            Conv::Up | Conv::Down => typ_result.clone(),
            Conv::Sub => typ::make::bool(),
        };
        make::call(&qid, vec![], vec![exp], &typ_ret)
    }

    // - Conversion functions

    /// The conversion function between two expanded types, generated once.
    fn conv_func(&mut self, conv: Conv, typ_from: &Typ, typ_to: &Typ) -> QId {
        let key = (conv, Print::to_string(typ_from), Print::to_string(typ_to));
        if let Some(qid) = self.qids_conv.get(&key) {
            return qid.clone();
        }
        // Register the name first, so recursive types call themselves
        let text = format!("{}_{}_{}", conv.prefix(), mangle(typ_from), mangle(typ_to));
        let mut text_unique = text.clone();
        while self
            .qids_conv
            .values()
            .any(|qid| *qid.id.node == *text_unique)
        {
            text_unique.push('_');
        }
        let qid = qid_generated(&text_unique);
        self.qids_conv.insert(key, qid.clone());
        let typ_ret = match conv {
            Conv::Up | Conv::Down => typ_to.clone(),
            Conv::Sub => typ::make::bool(),
        };
        let clauses = self.conv_clauses(conv, &qid, typ_from, typ_to, &typ_ret);
        self.stats.funcs += 1;
        self.stats.clauses += clauses.len();
        self.defs.push(make::func(
            &qid,
            Vec::new(),
            std::slice::from_ref(typ_from),
            &typ_ret,
            clauses,
        ));
        qid
    }

    /// The clauses of a conversion function, one per alternative of the input.
    fn conv_clauses(
        &mut self,
        conv: Conv,
        qid: &QId,
        typ_from: &Typ,
        typ_to: &Typ,
        typ_ret: &Typ,
    ) -> Vec<Clause> {
        let exp_x = self.fresh("x", typ_from);
        let mut clauses = Vec::new();
        match (&typ_from.node, &typ_to.node) {
            // A variant has one clause per alternative
            (TypKind::Var(..), TypKind::Var(..)) => {
                let Some((repr, theta)) = self.variant(typ_from) else { return clauses };
                let ctors = repr.ctors.clone();
                for ctor in &ctors {
                    let (mixop, typs_arg) = match ctor {
                        Ctor::Own(typ_case) => (
                            typ_case.not_typ.node.mixop().clone(),
                            typ_case.not_typ.node.args().to_vec(),
                        ),
                        Ctor::Inj(injection) => {
                            (injection.mixop.clone(), vec![injection.typ.clone()])
                        }
                    };
                    // Bind the alternative's arguments to fresh variables
                    let exps_arg: Vec<Exp> = typs_arg
                        .iter()
                        .map(|typ_arg| {
                            let typ_arg = subst_typ(&|id| theta.get(id), typ_arg)
                                .expect("case argument types instantiate");
                            self.fresh("a", &typ_arg)
                        })
                        .collect();
                    let ret = match ctor {
                        Ctor::Own(_) => self.conv_own(conv, &mixop, exps_arg.clone(), typ_to),
                        Ctor::Inj(_) => self.conv_inj(conv, exps_arg[0].clone(), typ_to),
                    };
                    let Some(ret) = ret else { continue };
                    let prems = vec![
                        make::prem_if(make::matches(exp_x.clone(), Pattern::Case(mixop.clone()))),
                        make::prem_let(make::case(&mixop, exps_arg, typ_from), exp_x.clone()),
                    ];
                    clauses.push(make::clause(vec![exp_x.clone()], prems, ret));
                }
            }
            // A tuple converts each component
            (TypKind::Tuple(typs_from), TypKind::Tuple(typs_to)) => {
                let exps: Vec<Exp> = typs_from.iter().map(|typ| self.fresh("a", typ)).collect();
                let exps_ret: Vec<Exp> = exps
                    .iter()
                    .zip(typs_to)
                    .map(|(exp, typ_to)| self.convert(conv, exp.clone(), typ_to))
                    .collect();
                let ret = match conv {
                    Conv::Up | Conv::Down => make::exp(ExpKind::Tuple(exps_ret), typ_ret),
                    Conv::Sub => exps_ret
                        .into_iter()
                        .reduce(make::and)
                        .unwrap_or_else(|| make::bool(true)),
                };
                let prems =
                    vec![make::prem_let(make::exp(ExpKind::Tuple(exps), typ_from), exp_x.clone())];
                clauses.push(make::clause(vec![exp_x], prems, ret));
            }
            // An option converts its content
            (TypKind::Iter(typ_elem_from, Iter::Opt), TypKind::Iter(typ_elem_to, Iter::Opt)) => {
                let ret_none = match conv {
                    Conv::Up | Conv::Down => make::exp(ExpKind::Opt(None), typ_ret),
                    Conv::Sub => make::bool(true),
                };
                let prems_none = vec![make::prem_if(make::matches(
                    exp_x.clone(),
                    Pattern::Opt(crate::lang::il::ast::OptPattern::None),
                ))];
                clauses.push(make::clause(vec![exp_x.clone()], prems_none, ret_none));
                let exp_elem = self.fresh("a", typ_elem_from);
                let exp_conv = self.convert(conv, exp_elem.clone(), typ_elem_to);
                let ret_some = match conv {
                    Conv::Up | Conv::Down => {
                        make::exp(ExpKind::Opt(Some(Box::new(exp_conv))), typ_ret)
                    }
                    Conv::Sub => exp_conv,
                };
                let prems_some = vec![
                    make::prem_if(make::matches(
                        exp_x.clone(),
                        Pattern::Opt(crate::lang::il::ast::OptPattern::Some),
                    )),
                    make::prem_let(
                        make::exp(ExpKind::Opt(Some(Box::new(exp_elem))), typ_from),
                        exp_x.clone(),
                    ),
                ];
                clauses.push(make::clause(vec![exp_x], prems_some, ret_some));
            }
            // A list converts its head and recurs on its tail
            (TypKind::Iter(typ_elem_from, Iter::List), TypKind::Iter(typ_elem_to, Iter::List)) => {
                let ret_nil = match conv {
                    Conv::Up | Conv::Down => make::exp(ExpKind::List(vec![]), typ_ret),
                    Conv::Sub => make::bool(true),
                };
                let prems_nil = vec![make::prem_if(make::matches(
                    exp_x.clone(),
                    Pattern::List(crate::lang::il::ast::ListPattern::Nil),
                ))];
                clauses.push(make::clause(vec![exp_x.clone()], prems_nil, ret_nil));
                let exp_head = self.fresh("h", typ_elem_from);
                let exp_tail = self.fresh("t", typ_from);
                let exp_conv = self.convert(conv, exp_head.clone(), typ_elem_to);
                let exp_rec = make::call(qid, vec![], vec![exp_tail.clone()], typ_ret);
                let ret_cons = match conv {
                    Conv::Up | Conv::Down => {
                        make::exp(ExpKind::Cons(Box::new(exp_conv), Box::new(exp_rec)), typ_ret)
                    }
                    Conv::Sub => make::and(exp_conv, exp_rec),
                };
                let prems_cons = vec![
                    make::prem_if(make::matches(
                        exp_x.clone(),
                        Pattern::List(crate::lang::il::ast::ListPattern::Cons),
                    )),
                    make::prem_let(
                        make::exp(ExpKind::Cons(Box::new(exp_head), Box::new(exp_tail)), typ_from),
                        exp_x.clone(),
                    ),
                ];
                clauses.push(make::clause(vec![exp_x], prems_cons, ret_cons));
            }
            _ => {}
        }
        clauses
    }

    /// The result for one of the input's own cases, `None` when it has none.
    fn conv_own(
        &mut self,
        conv: Conv,
        mixop: &Rc<tree::Mixop>,
        args: Vec<Exp>,
        typ_to: &Typ,
    ) -> Option<Exp> {
        let has_case = self
            .variant(typ_to)
            .is_some_and(|(repr, _)| repr.has_flat(mixop));
        match conv {
            Conv::Sub => Some(make::bool(has_case)),
            // The target builds the same case through its own alternatives
            Conv::Up | Conv::Down => has_case.then(|| self.build(typ_to, mixop, args)).flatten(),
        }
    }

    /// The result for an included alternative holding `exp_inner`.
    fn conv_inj(&mut self, conv: Conv, exp_inner: Exp, typ_to: &Typ) -> Option<Exp> {
        let typ_inner = make::typ_of(&exp_inner);
        let (is_all, is_any) = self.containment(&typ_inner, typ_to);
        match conv {
            Conv::Up => Some(self.up(exp_inner, typ_to)),
            // An alternative wholly inside the target passes, wholly outside fails
            Conv::Sub if is_all => Some(make::bool(true)),
            Conv::Sub if !is_any => Some(make::bool(false)),
            Conv::Sub => Some(self.convert(Conv::Sub, exp_inner, typ_to)),
            Conv::Down if is_all => Some(self.up(exp_inner, typ_to)),
            Conv::Down if !is_any => None,
            Conv::Down => Some(self.convert(Conv::Down, exp_inner, typ_to)),
        }
    }

    // - Rewriting

    /// Replaces every cast and subtype test inside `exp`, innermost first.
    fn rewrite_exp(&mut self, exp: &mut Exp) {
        walk::exp_children_mut(exp, &mut |exp_child| self.rewrite_exp(exp_child));
        let conv = match &exp.node {
            ExpKind::UpCast(..) => Conv::Up,
            ExpKind::DownCast(..) => Conv::Down,
            ExpKind::Sub(..) => Conv::Sub,
            _ => return,
        };
        let node = std::mem::replace(&mut exp.node, ExpKind::Bool(false));
        let (exp_inner, typ_to) = match node {
            ExpKind::UpCast(typ, exp_inner) | ExpKind::DownCast(typ, exp_inner) => {
                (*exp_inner, *typ)
            }
            ExpKind::Sub(exp_inner, typ) => (*exp_inner, *typ),
            _ => unreachable!("matched a cast above"),
        };
        let span = exp.span;
        *exp = self.convert(conv, exp_inner, &typ_to);
        exp.span = span;
    }

    /// The declared inclusions from the type of `exp` down to `typ_inner`, if any.
    fn steps_down(&self, exp: &Exp, typ_inner: &Typ) -> Option<Vec<inclusion::Step>> {
        let typ_outer = self.expand(&make::typ_of(exp))?;
        let typ_inner = self.expand(typ_inner)?;
        let TypKind::Var(name_inner, _) = &typ_inner.node else { return None };
        self.reprs
            .path(&typ_outer, name_inner)
            .filter(|steps| !steps.is_empty())
    }

    /// Rewrites one premise into `prems`, which may receive several.
    ///
    /// Outside an iteration, a subtype test along declared inclusions becomes
    /// one constructor test per step, binding the content between steps.
    fn rewrite_prem(&mut self, mut prem: Prem, is_iterated: bool, prems: &mut Vec<Prem>) {
        match &mut prem.node {
            // A test along several inclusions peels one constructor per premise
            PremKind::If(prem_if)
                if !is_iterated
                    && matches!(&prem_if.exp.node, ExpKind::Sub(exp_inner, typ)
                        if self.steps_down(exp_inner, typ).is_some_and(|steps| steps.len() > 1)) =>
            {
                let ExpKind::Sub(exp_inner, typ) = &mut prem_if.exp.node else {
                    unreachable!("matched a subtype test above")
                };
                self.rewrite_exp(exp_inner);
                let steps = self
                    .steps_down(exp_inner, typ)
                    .expect("matched declared inclusions above");
                let mut exp_cur = (**exp_inner).clone();
                for (idx, step) in steps.iter().enumerate() {
                    let pattern = Pattern::Case(step.mixop.clone());
                    let mut prem_test = make::prem_if(make::matches(exp_cur.clone(), pattern));
                    prem_test.span = prem.span;
                    prems.push(prem_test);
                    if idx + 1 < steps.len() {
                        // Bind the content to test the next constructor on it
                        let exp_tmp = self.fresh("c", &step.typ);
                        let typ_cur = make::typ_of(&exp_cur);
                        let exp_pattern = make::case(&step.mixop, vec![exp_tmp.clone()], &typ_cur);
                        prems.push(make::prem_let(exp_pattern, exp_cur));
                        exp_cur = exp_tmp;
                    }
                }
            }
            // A downcast along inclusions becomes a constructor pattern
            PremKind::Let(prem_let)
                if matches!(&prem_let.exp_r.node, ExpKind::DownCast(typ, exp_inner)
                    if self.steps_down(exp_inner, typ).is_some()) =>
            {
                let ExpKind::DownCast(typ, exp_inner) = &mut prem_let.exp_r.node else {
                    unreachable!("matched a downcast above")
                };
                self.rewrite_exp(exp_inner);
                let steps = self
                    .steps_down(exp_inner, typ)
                    .expect("matched declared inclusions above");
                let typ_outer = make::typ_of(exp_inner);
                let exp_r = (**exp_inner).clone();
                self.rewrite_exp(&mut prem_let.exp_l);
                let exp_l = std::mem::replace(&mut prem_let.exp_l, make::bool(false));
                prem_let.exp_l = Self::inject(exp_l, &typ_outer, &steps);
                prem_let.exp_r = exp_r;
                prems.push(prem);
            }
            // An iteration rewrites its premise in place
            PremKind::Iter(prem_iter) => {
                let prem_inner =
                    std::mem::replace(&mut *prem_iter.prem, make::prem_if(make::bool(true)));
                let mut prems_inner = Vec::new();
                self.rewrite_prem(prem_inner, true, &mut prems_inner);
                let [prem_inner] = <[Prem; 1]>::try_from(prems_inner)
                    .expect("an iterated premise rewrites to one premise");
                *prem_iter.prem = prem_inner;
                prems.push(prem);
            }
            _ => {
                walk::prem_exps_mut(&mut prem, &mut |exp| self.rewrite_exp(exp));
                prems.push(prem);
            }
        }
    }

    /// Rewrites every expression and premise of a unit.
    fn rewrite_unit(&mut self, unit: &mut walk::Unit<'_>) {
        for exp in &mut unit.inputs {
            self.rewrite_exp(exp);
        }
        let prems_old = std::mem::take(unit.prems);
        for prem in prems_old {
            self.rewrite_prem(prem, false, unit.prems);
        }
        for exp in &mut unit.outputs {
            self.rewrite_exp(exp);
        }
    }
}

// == Type definitions

/// The hint that marks an injection constructor for the host boundary.
fn hint_inject() -> Hint {
    let exp = phrase!(node: el::ast::ExpKind::Bool(true), span: Span::default());
    Hint { id: make::id(HINT_INJECT), exp }
}

/// Replaces a variant's flattened cases by its alternatives.
fn rewrite_typdef(reprs: &Reprs, typ: &mut DefinedTyp, stats: &mut Stats) {
    let name = Name::Qualified(typ.qid.clone());
    let Some(repr) = reprs.get(&name) else { return };
    if repr.injections().next().is_none() {
        return;
    }
    let DefTypKind::Variant(typ_cases) = &mut typ.def_typ.node else { return };
    // The variant itself is the origin of its injection constructors
    let targs = typ
        .tparams
        .iter()
        .map(|tparam| typ::make::var(Name::Bare(tparam.clone()), Vec::new()))
        .collect();
    let typ_origin = phrase!(
        node: crate::lang::il::ast::TypOriginKind { name: name.clone(), targs },
        span: Span::default(),
    );
    stats.types += 1;
    *typ_cases = repr
        .ctors
        .iter()
        .map(|ctor| match ctor {
            Ctor::Own(typ_case) => {
                let mut typ_case = typ_case.clone();
                typ_case.typ_origin = typ_origin.clone();
                typ_case
            }
            Ctor::Inj(injection) => {
                stats.injections += 1;
                let not_typ =
                    tree::Mixfix::new(injection.mixop.clone(), vec![injection.typ.clone()])
                        .expect("an injection constructor takes one argument");
                TypCase {
                    not_typ: phrase!(node: not_typ, span: Span::default()),
                    typ_origin: typ_origin.clone(),
                    hints: vec![hint_inject()],
                }
            }
        })
        .collect();
}

/// A builtin converting between the two numeric types.
fn builtin_num(text: &str, typ_param: Typ, typ_ret: Typ) -> Def {
    let builtin = BuiltinFunc {
        qid: qid_generated(text),
        tparams: Vec::new(),
        params: vec![phrase!(node: ParamKind::Exp(typ_param), span: Span::default())],
        typ: typ_ret,
        hints: Vec::new(),
    };
    phrase!(node: DefKind::MetaFunc(MetaFuncDef::Builtin(builtin)), span: Span::default())
}

// == Entry point

/// Makes every variant inclusion an explicit constructor.
pub fn apply(mut spec: Spec) -> (Spec, Stats) {
    let fresh = make::Fresh::new(&mut spec);
    let mut ctx = Context {
        tdenv: check::tdenv(&spec),
        reprs: Reprs::new(&spec),
        qids_conv: HashMap::new(),
        defs: Vec::new(),
        fresh,
        uses_num: false,
        stats: Stats::default(),
    };
    // Rewrite the signatures, which are printed but not run
    for def in spec.iter_mut().flat_map(|module| &mut module.defs) {
        match &mut def.node {
            DefKind::Rel(RelDef::Defined(rel)) => {
                let matches = rel
                    .rule_groups
                    .iter_mut()
                    .map(|group| &mut group.node.rule_match)
                    .chain(
                        rel.else_group
                            .iter_mut()
                            .map(|group| &mut group.node.rule_match),
                    );
                for rule_match in matches {
                    for exp in &mut rule_match.exps_signature {
                        ctx.rewrite_exp(exp);
                    }
                }
            }
            DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
                for row in &mut func.table_rows {
                    for exp in &mut row.node.exps_signature {
                        ctx.rewrite_exp(exp);
                    }
                }
            }
            _ => {}
        }
    }
    // Rewrite the inputs, premises, and outputs of every unit
    walk::spec_units(&mut spec, &mut |mut unit| ctx.rewrite_unit(&mut unit));
    // Rewrite the type definitions once no expression reads the old ones
    let mut stats = ctx.stats;
    for def in spec.iter_mut().flat_map(|module| &mut module.defs) {
        if let DefKind::Typ(TypDef::Defined(typ)) = &mut def.node {
            rewrite_typdef(&ctx.reprs, typ, &mut stats);
        }
    }
    // Append the generated definitions in their own module
    let mut defs = ctx.defs;
    if ctx.uses_num {
        defs.push(builtin_num(BUILTIN_NAT_TO_INT, typ::make::nat(), typ::make::int()));
        defs.push(builtin_num(BUILTIN_INT_TO_NAT, typ::make::int(), typ::make::nat()));
    }
    make::append(&mut spec, defs);
    (spec, stats)
}

/// Whether a type case is an injection constructor pass 1 added.
pub fn is_injection(typ_case: &TypCase) -> bool {
    typ_case
        .hints
        .iter()
        .any(|hint| hint.id.node.as_ref() == HINT_INJECT)
}
