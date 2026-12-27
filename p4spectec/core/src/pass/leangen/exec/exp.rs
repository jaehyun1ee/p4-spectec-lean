//! Expressions and patterns of an interaction-tree body as Lean terms
//!
//! A body runs in `OptionT m`, so an expression is a value and,
//! before it, the statements the value needs:
//! `xs[i]` is `let v ← SpecTec.ofOption xs[i]?` and then `v`,
//! and `$f(x)` is `let r ← call (Exec.Req.f x)` and then `r`.
//! `Ctx::exp` returns the value and appends the statements to `Ctx::stmts`.
//! An iterated expression maps its body over the lists it ranges over,
//! with `List.map` when the body needs no statement and `List.mapM` otherwise.
//!
//! `Ctx::bind` writes a binding: the left side is a Lean pattern,
//! followed by `| failure` when the pattern may not match.

use std::collections::{HashMap, HashSet};

use crate::lang::{
    al::ast::*,
    common::prim::{bool as prim_bool, num},
    il::ast::{ListPattern, OptPattern},
};

use super::super::{
    ast::{self, NameKind, Op, Stmt, Term},
    name::{self, Names},
    prop::exp::Stats,
    support,
    table::{self, CallKind, Table, TypShape},
    typ::{Res, TParams, Typs},
};
use super::Reqs;

/// A variable as a name under iterations.
pub(super) type VarKey = (String, Vec<Iter>);

/// An element variable of an iteration: its name and the whole it ranges over.
struct Bound {
    name: ast::Name,
    term_outer: Term,
}

/// The translation state of one body.
pub struct Ctx<'a> {
    pub typs: &'a Typs<'a>,
    table: &'a Table,
    pub(super) reqs: &'a Reqs,
    inline: HashSet<String>,
    names: Names,
    /// Lean names of the type parameters in scope.
    pub tparams: TParams,
    /// The variables bound so far, innermost scope last.
    pub(super) scopes: Vec<HashMap<VarKey, ast::Name>>,
    /// The function parameters, which stand for requests.
    pub(super) defs: HashMap<String, ast::Name>,
    /// The statements that come before the term being built.
    pub(super) stmts: Vec<Stmt>,
    /// The function that asks for a request.
    pub(super) name_call: ast::Name,
    pub stats: &'a mut Stats,
}

/// A right-nested combination of several terms.
fn nested(terms: &[Term], pair: impl Fn(Term, Term) -> Term + Copy) -> Term {
    match terms {
        [] => Term::Tuple(Vec::new()),
        [term] => term.clone(),
        [term, rest @ ..] => pair(term.clone(), nested(rest, pair)),
    }
}

/// The key of a function parameter, however its name is printed.
pub(super) fn key_def(text: &str) -> String {
    text.trim_start_matches('$').to_string()
}

/// The term that fails the alternative being run.
pub fn failure() -> Term {
    Term::lib("failure")
}

/// The statement that fails unless a condition holds.
pub fn check(term_cond: Term) -> Stmt {
    Stmt::Term(Term::app(Term::Name(support::check()), vec![term_cond]))
}

/// The term that returns a value.
pub fn pure(term: Term) -> Term {
    Term::app_lib("pure", vec![term])
}

/// Several values as one: the value itself, a tuple, or the unit.
pub fn tuple(mut terms: Vec<Term>) -> Term {
    if terms.len() == 1 { terms.remove(0) } else { Term::Tuple(terms) }
}

impl<'a> Ctx<'a> {
    /// A context for one body of a definition with the given type parameters.
    pub fn new(typs: &'a Typs<'a>, reqs: &'a Reqs, stats: &'a mut Stats) -> Self {
        let names = Names::new(typs.table.roots.iter().cloned());
        let mut ctx = Ctx {
            typs,
            table: typs.table,
            reqs,
            inline: HashSet::new(),
            names,
            tparams: TParams::new(),
            scopes: vec![HashMap::new()],
            defs: HashMap::new(),
            stmts: Vec::new(),
            name_call: ast::Name::lib("call"),
            stats,
        };
        ctx.name_call = ctx.fresh("call");
        ctx
    }

    /// Translates a type with the type parameters in scope.
    pub fn typ(&self, typ: &TypKind) -> Res<Term> {
        self.typs.term(&self.tparams, &self.inline, typ)
    }

    /// Takes a name no other variable of the body has.
    pub fn fresh(&mut self, base: &str) -> ast::Name {
        ast::Name::var(self.names.unique(NameKind::Var, base))
    }

    // - Variables

    /// The variable of exactly this name and these iterations, when bound.
    pub(super) fn lookup(&self, key: &VarKey) -> Option<ast::Name> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(key))
            .cloned()
    }

    /// The innermost variable of this name, whatever its iterations.
    fn lookup_text(&self, text: &str) -> Option<ast::Name> {
        self.scopes.iter().rev().find_map(|scope| {
            scope
                .iter()
                .find_map(|(key, name)| (key.0 == text).then(|| name.clone()))
        })
    }

    /// Binds a variable in the innermost scope and returns its Lean name.
    pub(super) fn declare(&mut self, name: &Name, iters: &[Iter]) -> ast::Name {
        let name_var = self.fresh(&name::var(name, iters));
        self.scopes
            .last_mut()
            .expect("a body has a scope")
            .insert((table::key(name), iters.to_vec()), name_var.clone());
        name_var
    }

    /// Binds a parameter that is a variable, alone or iterated alone.
    pub(super) fn var_param(&mut self, exp: &Exp) -> Option<ast::Name> {
        let (name, iters) = Self::var_whole(exp)?;
        if self.lookup_text(&table::key(name)).is_some() {
            return None;
        }
        Some(self.declare(name, &iters))
    }

    /// Reads an expression that is one variable under iterations: `x`, `x*`, `x?*`.
    fn var_whole(exp: &Exp) -> Option<(&Name, Vec<Iter>)> {
        match &exp.node {
            ExpKind::Name(name) => Some((name, Vec::new())),
            ExpKind::Iter(exp_body, ExpIter { iter, vars }) => {
                let (name, mut iters) = Self::var_whole(exp_body)?;
                let [var] = vars.as_slice() else { return None };
                if table::key(&var.name) != table::key(name) || var.iters != iters {
                    return None;
                }
                iters.push(*iter);
                Some((name, iters))
            }
            _ => None,
        }
    }

    /// The whole of a variable an iteration ranges over, which must be bound.
    fn whole(&self, var: &Var, iter: Iter) -> Res<ast::Name> {
        let mut iters = var.iters.clone();
        iters.push(iter);
        let key = (table::key(&var.name), iters);
        self.lookup(&key)
            .ok_or_else(|| format!("an iteration over the unbound variable {}", key.0))
    }

    // - Calls

    /// Translates the arguments of a request: types with their tests, values, functions.
    fn args(&mut self, targs: &[Targ], args: &[Arg], is_request: bool) -> Res<Vec<Term>> {
        let mut terms = Vec::new();
        for targ in targs {
            terms.push(self.typ(&targ.node)?);
            // A request carries the equality test of each type argument
            if is_request {
                terms.push(Term::lib("inferInstance"));
            }
        }
        for arg in args {
            match &arg.node {
                ArgKind::Exp(exp) => terms.push(self.exp(exp)?),
                ArgKind::Def(name) => terms.push(self.arg_def(name)?),
            }
        }
        Ok(terms)
    }

    /// Translates a function passed as an argument: the request it stands for.
    fn arg_def(&mut self, name: &Name) -> Res<Term> {
        let Name::Qualified(qid) = name else {
            let key = key_def(&table::key(name));
            let name_def = self.defs.get(&key);
            return name_def
                .cloned()
                .map(Term::Name)
                .ok_or_else(|| format!("unknown function parameter {key}"));
        };
        let key = format!("${}", table::key(qid));
        match self.reqs.by_key.get(&key) {
            // The function that builds the request from its arguments
            Some(req) if req.count_tparams == 0 => {
                let names: Vec<ast::Name> =
                    (0..req.count_params).map(|_| self.fresh("a")).collect();
                let terms: Vec<Term> = names.iter().cloned().map(Term::Name).collect();
                let term_req = self.reqs.term(req, terms.clone());
                let params = terms
                    .into_iter()
                    .map(|term| (term, Term::Wild))
                    .collect::<Vec<_>>();
                Ok(if params.is_empty() { term_req } else { Term::Lam(params, Box::new(term_req)) })
            }
            Some(_) => Err("a function with type parameters passed as an argument".to_string()),
            None => Err(format!("{key} passed as an argument, which has no request")),
        }
    }

    /// Translates a call to a term and tells whether the term is a plain value.
    ///
    /// A defined or extern function is asked for with a request;
    /// a builtin is a Lean function.
    pub(super) fn call(&mut self, name: &Name, targs: &[Targ], args: &[Arg]) -> Res<(Term, bool)> {
        self.stats.count("tree exp: call");
        let term_call = Term::Name(self.name_call.clone());
        let Name::Qualified(qid) = name else {
            let term_def = self.arg_def(name)?;
            let terms = self.args(targs, args, false)?;
            return Ok((Term::app(term_call, vec![Term::app(term_def, terms)]), false));
        };
        let key = table::key(qid);
        if let Some(req) = self.reqs.by_key.get(&format!("${key}")) {
            let terms = self.args(targs, args, true)?;
            let term_req = self.reqs.term(req, terms);
            return Ok((Term::app(term_call, vec![term_req]), false));
        }
        let info = self
            .table
            .funcs
            .get(&key)
            .ok_or_else(|| format!("unknown function {key}"))?;
        if info.kind != CallKind::Host {
            return Err(format!("a call of {key}, which has no interaction tree"));
        }
        let terms = self.args(targs, args, false)?;
        Ok((Term::app(Term::Name(info.name.clone()), terms), true))
    }

    /// Translates an invocation of a relation on its inputs to a request.
    pub(super) fn request_rel(&mut self, qid: &QId, exps_input: &[&Exp]) -> Res<Term> {
        self.stats.count("tree exp: relation");
        let key = table::key(qid);
        let req = self
            .reqs
            .by_key
            .get(&key)
            .ok_or_else(|| format!("an invocation of {key}, which has no interaction tree"))?;
        let terms = exps_input
            .iter()
            .map(|exp| self.exp(exp))
            .collect::<Res<Vec<_>>>()?;
        let term_req = self.reqs.term(req, terms);
        Ok(Term::app(Term::Name(self.name_call.clone()), vec![term_req]))
    }

    // - Iterations

    /// The element variables as one pattern and the wholes zipped together.
    fn zipped(iter: Iter, bounds: &[Bound]) -> (Term, Term) {
        let names: Vec<Term> = bounds
            .iter()
            .map(|bound| Term::Name(bound.name.clone()))
            .collect();
        let outers: Vec<Term> = bounds
            .iter()
            .map(|bound| bound.term_outer.clone())
            .collect();
        let pat = nested(&names, |term, rest| Term::Tuple(vec![term, rest]));
        let whole = nested(&outers, |term, rest| match iter {
            Iter::List => Term::app_lib("List.zip", vec![term, rest]),
            Iter::Opt => Term::app(Term::Name(support::zip_option()), vec![term, rest]),
        });
        (pat, whole)
    }

    /// Runs `body` for every element of an iteration and returns the collected values.
    ///
    /// The result is a list or an option of what `body` returns.
    /// Wholes zipped together must agree in length or presence.
    pub(super) fn mapped(
        &mut self,
        iter: Iter,
        vars: &[&Var],
        body: &mut dyn FnMut(&mut Self) -> Res<Term>,
    ) -> Res<Term> {
        if vars.is_empty() {
            return Err("an iteration over no variable".to_string());
        }
        // Bind an element variable for each whole
        let mut bounds = Vec::new();
        let mut scope = HashMap::new();
        for var in vars {
            let name_outer = self.whole(var, iter)?;
            let name = self.fresh(&name::var(&var.name, &var.iters));
            scope.insert((table::key(&var.name), var.iters.clone()), name.clone());
            bounds.push(Bound { name, term_outer: Term::Name(name_outer) });
        }
        // Translate the body with its own statements
        self.scopes.push(scope);
        let stmts_outer = std::mem::take(&mut self.stmts);
        let term_body = body(self);
        let mut stmts = std::mem::replace(&mut self.stmts, stmts_outer);
        self.scopes.pop();
        let term_body = term_body?;
        for pair in bounds.windows(2) {
            let measure = match iter {
                Iter::List => "List.length",
                Iter::Opt => "Option.isSome",
            };
            let term_l = Term::app_lib(measure, vec![pair[0].term_outer.clone()]);
            let term_r = Term::app_lib(measure, vec![pair[1].term_outer.clone()]);
            self.stmts.push(check(Term::infix(Op::BEq, term_l, term_r)));
        }
        let (pat, whole) = Self::zipped(iter, &bounds);
        // A body without statements is a plain map
        if stmts.is_empty() {
            let term_fun = Term::Lam(vec![(pat, Term::Wild)], Box::new(term_body));
            return Ok(match iter {
                Iter::List => Term::app_lib("List.map", vec![term_fun, whole]),
                Iter::Opt => Term::app_lib("Option.map", vec![term_fun, whole]),
            });
        }
        self.stats
            .count("tree: iteration with requests or partial operations");
        stmts.push(Stmt::Term(pure(term_body)));
        let term_fun = Term::Lam(vec![(pat, Term::Wild)], Box::new(Term::Do(stmts)));
        let term_map = match iter {
            Iter::List => Term::app_lib("List.mapM", vec![term_fun, whole]),
            Iter::Opt => Term::app_lib("Option.mapM", vec![term_fun, whole]),
        };
        let name_all = self.fresh("rs");
        self.stmts
            .push(Stmt::Bind(Term::Name(name_all.clone()), term_map));
        Ok(Term::Name(name_all))
    }

    /// Translates an iterated expression to a map over the lists it ranges over.
    fn iter(&mut self, exp: &Exp, exp_body: &Exp, exp_iter: &ExpIter) -> Res<Term> {
        let ExpIter { iter, vars } = exp_iter;
        // A variable iterated alone is the whole list or option itself
        if let Some((name, iters)) = Self::var_whole(exp) {
            let key = (table::key(name), iters);
            return self
                .lookup(&key)
                .map(Term::Name)
                .ok_or_else(|| format!("the unbound variable {}", key.0));
        }
        let vars: Vec<&Var> = vars.iter().collect();
        self.mapped(*iter, &vars, &mut |ctx| ctx.exp(exp_body))
    }

    // - Paths

    /// The type a path leads to.
    fn typ_path(path: &Path, typ_root: &TypKind) -> TypKind {
        match &path.node {
            PathKind::Root => typ_root.clone(),
            _ => path.note.as_ref().clone(),
        }
    }

    /// Binds the element of `term_base` at `term_idx`, which must exist.
    fn idx(&mut self, typ_base: &TypKind, term_base: Term, term_idx: Term) -> Term {
        let term_get = if self.typs.is_text(typ_base) {
            Term::app(Term::Name(support::text_get()), vec![term_base, term_idx])
        } else {
            Term::Index(Box::new(term_base), Box::new(term_idx))
        };
        let name_value = self.fresh("v");
        let term_some = Term::app(Term::Name(support::of_option()), vec![term_get]);
        self.stmts
            .push(Stmt::Bind(Term::Name(name_value.clone()), term_some));
        Term::Name(name_value)
    }

    /// Translates the value a path leads to inside `term_root`.
    fn path_get(&mut self, term_root: &Term, typ_root: &TypKind, path: &Path) -> Res<Term> {
        match &path.node {
            PathKind::Root => Ok(term_root.clone()),
            PathKind::Dot(path_inner, atom) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let name_field = self
                    .typs
                    .field(&Self::typ_path(path_inner, typ_root), atom)?;
                Ok(Term::app(Term::Name(name_field), vec![term]))
            }
            PathKind::Idx(path_inner, exp_idx) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let term_idx = self.exp(exp_idx)?;
                Ok(self.idx(&Self::typ_path(path_inner, typ_root), term, term_idx))
            }
            PathKind::Slice(..) => Err("an update through a slice".to_string()),
        }
    }

    /// Translates `term_root` with the value a path leads to replaced by `term_value`.
    fn path_set(
        &mut self,
        term_root: &Term,
        typ_root: &TypKind,
        path: &Path,
        term_value: Term,
    ) -> Res<Term> {
        match &path.node {
            PathKind::Root => Ok(term_value),
            // Rebuild the struct around the new field
            PathKind::Dot(path_inner, atom) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let key = table::key(atom);
                let (name_ctor, fields) =
                    self.typs.fields(&Self::typ_path(path_inner, typ_root))?;
                let terms = fields
                    .into_iter()
                    .map(|(key_field, name_field)| {
                        if key_field == key {
                            term_value.clone()
                        } else {
                            Term::app(Term::Name(name_field), vec![term.clone()])
                        }
                    })
                    .collect();
                let term_struct = Term::app(Term::Name(name_ctor), terms);
                self.path_set(term_root, typ_root, path_inner, term_struct)
            }
            // Replace the element, which must exist
            PathKind::Idx(path_inner, exp_idx) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let term_idx = self.exp(exp_idx)?;
                let is_text = self.typs.is_text(&Self::typ_path(path_inner, typ_root));
                let (term_len, term_set) = if is_text {
                    (
                        Term::app_lib("String.length", vec![term.clone()]),
                        Term::app(
                            Term::Name(support::text_set()),
                            vec![term, term_idx.clone(), term_value],
                        ),
                    )
                } else {
                    (
                        Term::app_lib("List.length", vec![term.clone()]),
                        Term::app_lib("List.set", vec![term, term_idx.clone(), term_value]),
                    )
                };
                let term_inside = Term::infix(Op::Lt, term_idx, term_len);
                self.stmts
                    .push(check(Term::app_lib("decide", vec![term_inside])));
                self.path_set(term_root, typ_root, path_inner, term_set)
            }
            PathKind::Slice(..) => Err("an update through a slice".to_string()),
        }
    }

    // - Terms

    /// Translates an operand of a numeric operator at the operator's type.
    ///
    /// A natural operand of an integer operator, such as the `1` of `-1`,
    /// is an integer.
    fn operand(&mut self, op_typ: OpTyp, exp: &Exp) -> Res<Term> {
        let is_nat = matches!(self.typs.expand(&exp.note), TypKind::Num(num::Typ::Nat));
        if op_typ != OpTyp::Int || !is_nat {
            return self.exp(exp);
        }
        match &exp.node {
            ExpKind::Num(number) => Ok(Term::Int(num::to_int(number).to_string())),
            _ => Ok(Term::app_lib("Int.ofNat", vec![self.exp(exp)?])),
        }
    }

    /// Translates a comparison to a boolean; an order is a proposition Lean decides.
    pub(super) fn cmp(&mut self, op: &CmpOp, op_typ: OpTyp, exp_l: &Exp, exp_r: &Exp) -> Res<Term> {
        let term_l = self.operand(op_typ, exp_l)?;
        let term_r = self.operand(op_typ, exp_r)?;
        let order =
            |op| Term::app_lib("decide", vec![Term::infix(op, term_l.clone(), term_r.clone())]);
        Ok(match op {
            CmpOp::Bool(prim_bool::CmpOp::Eq) => Term::infix(Op::BEq, term_l, term_r),
            CmpOp::Bool(prim_bool::CmpOp::Ne) => Term::infix(Op::BNe, term_l, term_r),
            CmpOp::Num(num::CmpOp::Lt) => order(Op::Lt),
            CmpOp::Num(num::CmpOp::Gt) => order(Op::Gt),
            CmpOp::Num(num::CmpOp::Le) => order(Op::Le),
            CmpOp::Num(num::CmpOp::Ge) => order(Op::Ge),
        })
    }

    /// Translates expressions in order.
    pub fn exps(&mut self, exps: &[Exp]) -> Res<Vec<Term>> {
        exps.iter().map(|exp| self.exp(exp)).collect()
    }

    /// Translates a test of a value against a shape to a boolean.
    pub(super) fn matches(&mut self, term: Term, typ: &TypKind, pattern: &Pattern) -> Res<Term> {
        match pattern {
            Pattern::List(ListPattern::Nil) => Ok(Term::app_lib("List.isEmpty", vec![term])),
            Pattern::List(ListPattern::Cons) => {
                Ok(Term::BNot(Box::new(Term::app_lib("List.isEmpty", vec![term]))))
            }
            Pattern::List(ListPattern::Fixed(count)) => Ok(Term::infix(
                Op::BEq,
                Term::app_lib("List.length", vec![term]),
                Term::Nat(count.to_string()),
            )),
            Pattern::Opt(OptPattern::None) => Ok(Term::app_lib("Option.isNone", vec![term])),
            Pattern::Opt(OptPattern::Some) => Ok(Term::app_lib("Option.isSome", vec![term])),
            Pattern::Case(mixop) => {
                let (name_ctor, count) = self.typs.ctor(typ, mixop)?;
                // The only case of a type always matches
                if self.count_cases(typ)? == 1 {
                    return Ok(Term::lib("true"));
                }
                let pat = Term::app(Term::Name(name_ctor), vec![Term::Wild; count]);
                Ok(Term::Matches(Box::new(term), Box::new(pat)))
            }
        }
    }

    /// The number of cases of the variant a type names.
    fn count_cases(&self, typ: &TypKind) -> Res<usize> {
        match &self.typs.info(typ)?.shape {
            TypShape::Variant(cases) => Ok(cases.len()),
            _ => Err("a case of a type that is not a variant".to_string()),
        }
    }

    /// Translates an expression to its value, after the statements it needs.
    pub fn exp(&mut self, exp: &Exp) -> Res<Term> {
        match &exp.node {
            ExpKind::Bool(value) => Ok(Term::lib(if *value { "true" } else { "false" })),
            ExpKind::Num(num::Number::Nat(nat)) => Ok(Term::Nat(nat.to_string())),
            ExpKind::Num(num::Number::Int(int)) => Ok(Term::Int(int.to_string())),
            ExpKind::Text(value) => Ok(Term::Str(value.clone())),
            ExpKind::Name(name) => {
                let text = table::key(name);
                self.lookup_text(&text)
                    .map(Term::Name)
                    .ok_or_else(|| format!("the unbound variable {text}"))
            }
            ExpKind::Un(UnOp::Num(num::UnOp::Plus), op_typ, exp_inner) => {
                self.operand(*op_typ, exp_inner)
            }
            // Negation yields an integer whatever its operand is
            ExpKind::Un(UnOp::Num(num::UnOp::Minus), _, exp_inner) => {
                Ok(Term::Neg(Box::new(self.operand(OpTyp::Int, exp_inner)?)))
            }
            ExpKind::Bin(BinOp::Num(op), op_typ, exp_l, exp_r) => {
                let op = match op {
                    num::BinOp::Add => Op::Add,
                    num::BinOp::Sub => Op::Sub,
                    num::BinOp::Mul => Op::Mul,
                    num::BinOp::Div => Op::Div,
                    num::BinOp::Mod => Op::Mod,
                    num::BinOp::Pow => Op::Pow,
                };
                let term_l = self.operand(*op_typ, exp_l)?;
                let term_r = self.operand(*op_typ, exp_r)?;
                Ok(Term::infix(op, term_l, term_r))
            }
            ExpKind::Un(UnOp::Bool(prim_bool::UnOp::Not), _, exp_inner) => {
                Ok(Term::BNot(Box::new(self.exp(exp_inner)?)))
            }
            ExpKind::Bin(BinOp::Bool(op), _, exp_l, exp_r) => {
                let term_l = self.exp(exp_l)?;
                let term_r = self.exp(exp_r)?;
                Ok(match op {
                    prim_bool::BinOp::And => Term::infix(Op::BAnd, term_l, term_r),
                    prim_bool::BinOp::Or => Term::infix(Op::BOr, term_l, term_r),
                    prim_bool::BinOp::Impl => {
                        Term::infix(Op::BOr, Term::BNot(Box::new(term_l)), term_r)
                    }
                    prim_bool::BinOp::Equiv => Term::infix(Op::BEq, term_l, term_r),
                })
            }
            ExpKind::Cmp(op, op_typ, exp_l, exp_r) => self.cmp(op, *op_typ, exp_l, exp_r),
            ExpKind::Mem(exp_l, exp_r) => {
                let term_l = self.exp(exp_l)?;
                let term_r = self.exp(exp_r)?;
                Ok(Term::app_lib("List.contains", vec![term_r, term_l]))
            }
            ExpKind::Match(exp_tested, pattern) => {
                let term = self.exp(exp_tested)?;
                self.matches(term, &exp_tested.note, pattern)
            }
            ExpKind::UpCast(..) | ExpKind::DownCast(..) | ExpKind::Sub(..) => {
                Err("a cast, which pass 1 removes".to_string())
            }
            ExpKind::Tuple(exps) => Ok(Term::Tuple(self.exps(exps)?)),
            ExpKind::Case(not_exp) => {
                let (name_ctor, _) = self.typs.ctor(&exp.note, not_exp.mixop())?;
                let terms = self.exps(not_exp.args())?;
                Ok(Term::app(Term::Name(name_ctor), terms))
            }
            ExpKind::Str(exp_fields) => {
                let (name_ctor, fields) = self.typs.fields(&exp.note)?;
                let mut terms = Vec::new();
                for (key, _) in &fields {
                    let exp_field = exp_fields
                        .iter()
                        .find(|exp_field| table::key(&exp_field.atom) == *key)
                        .ok_or_else(|| format!("a struct without its field {key}"))?;
                    terms.push(self.exp(&exp_field.exp)?);
                }
                Ok(Term::app(Term::Name(name_ctor), terms))
            }
            ExpKind::Opt(None) => Ok(Term::lib("none")),
            ExpKind::Opt(Some(exp_inner)) => Ok(Term::app_lib("some", vec![self.exp(exp_inner)?])),
            ExpKind::List(exps) => Ok(Term::List(self.exps(exps)?)),
            ExpKind::Cons(exp_l, exp_r) => {
                Ok(Term::infix(Op::Cons, self.exp(exp_l)?, self.exp(exp_r)?))
            }
            ExpKind::Cat(exp_l, exp_r) => {
                Ok(Term::infix(Op::Append, self.exp(exp_l)?, self.exp(exp_r)?))
            }
            ExpKind::Len(exp_inner) => {
                let length = match self.typs.expand(&exp_inner.note) {
                    TypKind::Text => "String.length",
                    _ => "List.length",
                };
                Ok(Term::app_lib(length, vec![self.exp(exp_inner)?]))
            }
            ExpKind::Dot(exp_inner, atom) => {
                let name_field = self.typs.field(&exp_inner.note, atom)?;
                Ok(Term::app(Term::Name(name_field), vec![self.exp(exp_inner)?]))
            }
            // The element must exist, or the alternative fails
            ExpKind::Idx(exp_base, exp_idx) => {
                self.stats.count("tree: partial operation");
                let term_base = self.exp(exp_base)?;
                let term_idx = self.exp(exp_idx)?;
                Ok(self.idx(&exp_base.note, term_base, term_idx))
            }
            // The slice must lie inside the list, or the alternative fails
            ExpKind::Slice(exp_base, exp_idx, exp_len) => {
                self.stats.count("tree: partial operation");
                let term_base = self.exp(exp_base)?;
                let term_idx = self.exp(exp_idx)?;
                let term_len = self.exp(exp_len)?;
                let term_end = Term::infix(Op::Add, term_idx.clone(), term_len.clone());
                let is_text = self.typs.is_text(&exp_base.note);
                let length = if is_text { "String.length" } else { "List.length" };
                let term_bound = Term::app_lib(length, vec![term_base.clone()]);
                let term_inside = Term::infix(Op::Le, term_end, term_bound);
                self.stmts
                    .push(check(Term::app_lib("decide", vec![term_inside])));
                if is_text {
                    return Ok(Term::app(
                        Term::Name(support::text_slice()),
                        vec![term_base, term_idx, term_len],
                    ));
                }
                let term_drop = Term::app_lib("List.drop", vec![term_idx, term_base]);
                Ok(Term::app_lib("List.take", vec![term_len, term_drop]))
            }
            ExpKind::Upd(exp_base, path, exp_value) => {
                self.stats.count("tree: partial operation");
                let term_base = self.exp(exp_base)?;
                let term_value = self.exp(exp_value)?;
                self.path_set(&term_base, &exp_base.note, path, term_value)
            }
            // A request made inside an expression binds its answer first
            ExpKind::Call(name, targs, args) => {
                let (term, is_value) = self.call(name, targs, args)?;
                if is_value {
                    return Ok(term);
                }
                let name_answer = self.fresh("r");
                self.stmts
                    .push(Stmt::Bind(Term::Name(name_answer.clone()), term));
                Ok(Term::Name(name_answer))
            }
            ExpKind::Iter(exp_body, exp_iter) => self.iter(exp, exp_body, exp_iter),
        }
    }

    // - Patterns

    /// Translates the left side of a binding to a Lean pattern.
    ///
    /// Returns the pattern and whether it matches every value of its type.
    /// `stmts_post` receives what must follow the binding:
    /// a comparison for a variable already bound,
    /// and the unzipping of a list bound to an iterated pattern.
    fn pat(&mut self, exp: &Exp, stmts_post: &mut Vec<Stmt>) -> Res<(Term, bool)> {
        // A variable under iterations binds the whole list or option
        if let Some((name, iters)) = Self::var_whole(exp) {
            return Ok((self.pat_var(name, &iters, stmts_post), true));
        }
        match &exp.node {
            ExpKind::Iter(exp_body, exp_iter) => {
                Ok((self.pat_iter(exp_body, exp_iter, stmts_post)?, true))
            }
            ExpKind::Tuple(exps) => {
                let (pats, is_total) = self.pats(exps, stmts_post)?;
                Ok((Term::Tuple(pats), is_total))
            }
            ExpKind::Case(not_exp) => {
                let (name_ctor, _) = self.typs.ctor(&exp.note, not_exp.mixop())?;
                let count = self.count_cases(&exp.note)?;
                let (pats, is_total) = self.pats(not_exp.args(), stmts_post)?;
                Ok((Term::app(Term::Name(name_ctor), pats), is_total && count == 1))
            }
            ExpKind::Str(exp_fields) => {
                let (name_ctor, fields) = self.typs.fields(&exp.note)?;
                let mut pats = Vec::new();
                let mut is_total = true;
                for (key, _) in &fields {
                    let exp_field = exp_fields
                        .iter()
                        .find(|exp_field| table::key(&exp_field.atom) == *key)
                        .ok_or_else(|| format!("a struct pattern without its field {key}"))?;
                    let (pat, is_total_field) = self.pat(&exp_field.exp, stmts_post)?;
                    pats.push(pat);
                    is_total &= is_total_field;
                }
                Ok((Term::app(Term::Name(name_ctor), pats), is_total))
            }
            ExpKind::Opt(None) => Ok((Term::lib("none"), false)),
            ExpKind::Opt(Some(exp_inner)) => {
                let (pat, _) = self.pat(exp_inner, stmts_post)?;
                Ok((Term::app_lib("some", vec![pat]), false))
            }
            ExpKind::List(exps) => {
                let (pats, _) = self.pats(exps, stmts_post)?;
                Ok((Term::List(pats), false))
            }
            ExpKind::Cons(exp_l, exp_r) => {
                let (pat_l, _) = self.pat(exp_l, stmts_post)?;
                let (pat_r, _) = self.pat(exp_r, stmts_post)?;
                Ok((Term::infix(Op::Cons, pat_l, pat_r), false))
            }
            ExpKind::Bool(value) => Ok((Term::lib(if *value { "true" } else { "false" }), false)),
            ExpKind::Num(num::Number::Nat(nat)) => Ok((Term::Nat(nat.to_string()), false)),
            ExpKind::Text(value) => Ok((Term::Str(value.clone()), false)),
            // Any other expression is a value the bound one must equal
            _ => {
                let term = self.exp(exp)?;
                let name_value = self.fresh("v");
                let term_same = Term::infix(Op::BEq, Term::Name(name_value.clone()), term);
                stmts_post.push(check(term_same));
                Ok((Term::Name(name_value), true))
            }
        }
    }

    /// Translates several patterns and tells whether all of them always match.
    fn pats(&mut self, exps: &[Exp], stmts_post: &mut Vec<Stmt>) -> Res<(Vec<Term>, bool)> {
        let mut pats = Vec::new();
        let mut is_total = true;
        for exp in exps {
            let (pat, is_total_one) = self.pat(exp, stmts_post)?;
            pats.push(pat);
            is_total &= is_total_one;
        }
        Ok((pats, is_total))
    }

    /// Binds a pattern variable, or compares against it when it is bound already.
    fn pat_var(&mut self, name: &Name, iters: &[Iter], stmts_post: &mut Vec<Stmt>) -> Term {
        match self.lookup_text(&table::key(name)) {
            Some(name_bound) => {
                let name_value = self.fresh("v");
                let term_bound = Term::Name(name_bound);
                let term_same = Term::infix(Op::BEq, Term::Name(name_value.clone()), term_bound);
                stmts_post.push(check(term_same));
                Term::Name(name_value)
            }
            None => Term::Name(self.declare(name, iters)),
        }
    }

    /// Binds a list or option whose every element matches a pattern.
    ///
    /// `(x, y)*` binds the list to a fresh variable `v`, then unzips it:
    /// `let rs := List.map (fun (x, y) => (x, y)) v`, `let xs := …`.
    /// A pattern that may not match maps with `List.mapM` and fails on a mismatch.
    fn pat_iter(
        &mut self,
        exp_body: &Exp,
        exp_iter: &ExpIter,
        stmts_post: &mut Vec<Stmt>,
    ) -> Res<Term> {
        self.stats.count("tree: binding to an iterated pattern");
        let ExpIter { iter, vars } = exp_iter;
        let name_whole = self.fresh("v");
        // Translate the element pattern with its variables in a scope of their own
        self.scopes.push(HashMap::new());
        let mut stmts_inner = Vec::new();
        let result = self.pat(exp_body, &mut stmts_inner);
        let names_elem: Vec<Option<ast::Name>> = vars
            .iter()
            .map(|var| self.lookup(&(table::key(&var.name), var.iters.clone())))
            .collect();
        self.scopes.pop();
        let (pat_elem, is_total) = result?;
        let names_elem = names_elem
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| "an iterated pattern that does not bind its variables".to_string())?;
        let terms_elem: Vec<Term> = names_elem.into_iter().map(Term::Name).collect();
        let term_elems = tuple(terms_elem.clone());
        let (map, map_run) = match iter {
            Iter::List => ("List.map", "List.mapM"),
            Iter::Opt => ("Option.map", "Option.mapM"),
        };
        let term_whole = Term::Name(name_whole.clone());
        // Collect the variables of every element
        let name_all = self.fresh("rs");
        if is_total && stmts_inner.is_empty() {
            let term_fun = Term::Lam(vec![(pat_elem, Term::Wild)], Box::new(term_elems.clone()));
            let term_map = Term::app_lib(map, vec![term_fun, term_whole]);
            stmts_post.push(Stmt::Let(Term::Name(name_all.clone()), term_map));
        } else {
            let name_elem = self.fresh("v");
            let term_elem = Term::Name(name_elem.clone());
            let mut stmts = vec![if is_total {
                Stmt::Let(pat_elem, term_elem)
            } else {
                Stmt::LetOr(pat_elem, term_elem, failure())
            }];
            stmts.extend(stmts_inner);
            stmts.push(Stmt::Term(pure(term_elems.clone())));
            let term_fun =
                Term::Lam(vec![(Term::Name(name_elem), Term::Wild)], Box::new(Term::Do(stmts)));
            let term_map = Term::app_lib(map_run, vec![term_fun, term_whole]);
            stmts_post.push(Stmt::Bind(Term::Name(name_all.clone()), term_map));
        }
        // Bind the whole of each variable
        for (var, term_elem) in vars.iter().zip(&terms_elem) {
            let mut iters = var.iters.clone();
            iters.push(*iter);
            let name_var = self.declare(&var.name, &iters);
            let term_fun =
                Term::Lam(vec![(term_elems.clone(), Term::Wild)], Box::new(term_elem.clone()));
            let term_var = Term::app_lib(map, vec![term_fun, Term::Name(name_all.clone())]);
            stmts_post.push(Stmt::Let(Term::Name(name_var), term_var));
        }
        Ok(Term::Name(name_whole))
    }

    /// Appends the statement that binds patterns to a term.
    ///
    /// `is_value` tells a plain value from a computation to run.
    /// No pattern at all runs the computation for its effect.
    pub(super) fn bind(&mut self, exps_pat: &[&Exp], term: Term, is_value: bool) -> Res<()> {
        let mut stmts_post = Vec::new();
        let mut pats = Vec::new();
        let mut is_total = true;
        for exp in exps_pat {
            let (pat, is_total_one) = self.pat(exp, &mut stmts_post)?;
            pats.push(pat);
            is_total &= is_total_one;
        }
        let pat = if pats.is_empty() { Term::Wild } else { tuple(pats) };
        let stmt = match (is_value, is_total) {
            (true, true) => Stmt::Let(pat, term),
            (true, false) => Stmt::LetOr(pat, term, failure()),
            (false, true) => Stmt::Bind(pat, term),
            (false, false) => Stmt::BindOr(pat, term, failure()),
        };
        self.stmts.push(stmt);
        self.stmts.extend(stmts_post);
        Ok(())
    }
}
