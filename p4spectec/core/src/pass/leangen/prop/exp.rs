//! Lean terms and propositions for the expressions and premises of one constructor
//!
//! A `Ctx` translates one rule or clause.
//! Every variable becomes an implicit argument of the constructor,
//! declared on first use; `exp` translates an expression to a term,
//! `prop` translates a condition to a proposition, and `prems` translates
//! premises to hypotheses.
//!
//! ```text
//! let TUPLE t* = t'            t' = Test.type.TUPLE ts
//! if t matches TUPLE %         ∃ a, t = Test.type.TUPLE a
//! let n = $width(t)            Test.width t n
//! -- Type_eq:/ t_a ~~ t_b      ¬ Test.Type_eq t_a t_b
//! (if r matches OK)*{r <- r*}  ∀ r, r ∈ rs → r = Test.castResult.OK
//! ```
//!
//! A partial operation such as `xs[i]` becomes a fresh variable
//! with a side hypothesis `xs[i]? = some v` in the enclosing scope.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::lang::{
    al::ast::*,
    common::prim::{bool as prim_bool, num},
    hints::input::InputHint,
    il::ast::{ListPattern, OptPattern},
};

use super::super::{
    ast::{self, Binder, NameKind, Op, Term},
    name::{self, Names},
    support,
    table::{self, CallKind, Table, TypShape},
    typ::{Res, TParams, Typs, iterate},
};

// == Statistics

/// Counts of what the generator met, by label.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub counts: BTreeMap<String, usize>,
}

impl Stats {
    /// Adds one to the count of `label`.
    pub fn count(&mut self, label: &str) {
        *self.counts.entry(label.to_string()).or_default() += 1;
    }
}

// == Scopes

/// A variable as a name under iterations.
type VarKey = (String, Vec<Iter>);

/// What opens a scope inside a constructor.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    /// The variables of an iterated premise, bound by `∀`.
    Forall,
    /// The variables of an iterated expression, bound by `fun`.
    Lambda,
    /// The variables of a whole rule or clause.
    Exists,
}

/// The variables, side hypotheses, and binders of one scope.
struct Scope {
    kind: ScopeKind,
    vars: HashMap<VarKey, ast::Name>,
    sides: Vec<Term>,
    binders: Vec<(ast::Name, Term)>,
}

/// An element variable of an iteration: its name, its type, and the whole.
struct Bound {
    name: ast::Name,
    typ: Term,
    term_outer: Term,
}

/// The translation state of one constructor.
pub struct Ctx<'a> {
    pub typs: &'a Typs<'a>,
    table: &'a Table,
    /// Aliases to unfold, inside the block that defines them.
    inline: &'a HashSet<String>,
    /// Relations and functions that stand for others here, by printed name.
    renames: &'a HashMap<String, ast::Name>,
    names: Names,
    /// Lean names of the type parameters in scope.
    pub tparams: TParams,
    /// The scope of the constructor itself, never popped.
    top: Scope,
    scopes: Vec<Scope>,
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

impl<'a> Ctx<'a> {
    /// A context for one constructor of a definition with the given type parameters.
    pub fn new(
        typs: &'a Typs<'a>,
        inline: &'a HashSet<String>,
        renames: &'a HashMap<String, ast::Name>,
        stats: &'a mut Stats,
        tparams: &[String],
    ) -> Self {
        let mut names = Names::new(typs.table.roots.iter().cloned());
        let tparams = tparams
            .iter()
            .map(|tparam| (tparam.clone(), ast::Name::var(names.unique(NameKind::Var, tparam))))
            .collect();
        let top = Scope {
            kind: ScopeKind::Exists,
            vars: HashMap::new(),
            sides: Vec::new(),
            binders: Vec::new(),
        };
        Ctx {
            typs,
            table: typs.table,
            inline,
            renames,
            names,
            tparams,
            top,
            scopes: Vec::new(),
            stats,
        }
    }

    /// Translates a type with the type parameters in scope.
    pub fn typ(&self, typ: &TypKind) -> Res<Term> {
        self.typs.term(&self.tparams, self.inline, typ)
    }

    // - Scopes

    /// The innermost scope, or the constructor's own.
    fn scope(&mut self) -> &mut Scope {
        self.scopes.last_mut().unwrap_or(&mut self.top)
    }

    /// Takes the side hypotheses of the current scope.
    pub fn sides(&mut self) -> Vec<Term> {
        std::mem::take(&mut self.scope().sides)
    }

    /// Takes the implicit arguments of the constructor.
    pub fn binders_top(&mut self) -> Vec<Binder> {
        std::mem::take(&mut self.top.binders)
            .into_iter()
            .map(|(name, typ)| Binder::implicit(name, typ))
            .collect()
    }

    /// Takes a fresh hypothesis name.
    pub fn hyp(&mut self) -> ast::Name {
        ast::Name::var(self.names.unique(NameKind::Var, "h"))
    }

    /// Adds a hypothesis the current term needs; a mapped iteration has no place for one.
    fn side(&mut self, term: Term) -> Res<()> {
        let scope = self.scope();
        if scope.kind == ScopeKind::Lambda {
            return Err("a partial operation under an iterated expression".to_string());
        }
        if !scope.sides.contains(&term) {
            scope.sides.push(term);
        }
        Ok(())
    }

    /// Declares a variable for the result of a partial operation.
    fn fresh(&mut self, base: &str, typ: Term) -> Res<ast::Name> {
        if self.scope().kind == ScopeKind::Lambda {
            return Err("a partial operation under an iterated expression".to_string());
        }
        let name = ast::Name::var(self.names.unique(NameKind::Var, base));
        self.scope().binders.push((name.clone(), typ));
        Ok(name)
    }

    // - Variables

    /// The Lean name of a variable under its iterations, declared on first use.
    fn var(&mut self, name: &Name, iters: &[Iter], typ: &Typ) -> Res<ast::Name> {
        let key = (table::key(name), iters.to_vec());
        // An iteration in scope may bind the variable
        for scope in self.scopes.iter().rev() {
            if let Some(name_var) = scope.vars.get(&key) {
                return Ok(name_var.clone());
            }
        }
        if let Some(name_var) = self.top.vars.get(&key) {
            return Ok(name_var.clone());
        }
        let term_typ = self.typ(&iterate(typ, iters).node)?;
        let name_var = ast::Name::var(self.names.unique(NameKind::Var, &name::var(name, iters)));
        self.top.vars.insert(key, name_var.clone());
        self.top.binders.push((name_var.clone(), term_typ));
        Ok(name_var)
    }

    /// The Lean name of a variable written without iterations.
    fn var_plain(&mut self, name: &Name, typ: &TypKind) -> Res<ast::Name> {
        let text = table::key(name);
        // An iteration binds the name at the dimension it iterates over
        for scope in self.scopes.iter().rev() {
            if let Some(name_var) = scope
                .vars
                .iter()
                .find_map(|(key, name_var)| (key.0 == text).then_some(name_var))
            {
                return Ok(name_var.clone());
            }
        }
        let typ = crate::phrase!(node: typ.clone(), span: Default::default());
        self.var(name, &[], &typ)
    }

    /// Declares the relation that stands for a function parameter.
    pub fn bind_def(&mut self, name: &Name, typ: Term) -> ast::Name {
        let key = (format!("${}", table::key(name)), Vec::new());
        let name_def = ast::Name::var(self.names.unique(NameKind::Var, &name.id().node));
        self.top.vars.insert(key, name_def.clone());
        self.top.binders.push((name_def.clone(), typ));
        name_def
    }

    /// The relation that stands for a function parameter.
    fn def(&mut self, name: &Name) -> Res<ast::Name> {
        let key = (format!("${}", table::key(name)), Vec::new());
        self.top
            .vars
            .get(&key)
            .cloned()
            .ok_or_else(|| format!("unknown function parameter {}", key.0))
    }

    // - Types of expressions

    /// The constructor of a case of the variant an expression's type names.
    fn ctor(&self, typ: &TypKind, mixop: &Mixop) -> Res<(ast::Name, usize)> {
        let info = self.typs.info(typ)?;
        let TypShape::Variant(cases) = &info.shape else {
            return Err("a case of a type that is not a variant".to_string());
        };
        let key = name::key_mixop(mixop);
        let case = cases
            .iter()
            .find(|case| case.key == key)
            .ok_or_else(|| format!("a case {key} its type does not have"))?;
        Ok((case.ctor.clone(), case.typs.len()))
    }

    /// The constructor and the projections of the struct a type names, in field order.
    fn fields(&self, typ: &TypKind) -> Res<(ast::Name, Vec<(String, ast::Name)>)> {
        let info = self.typs.info(typ)?;
        let TypShape::Struct(fields) = &info.shape else {
            return Err("a field of a type that is not a struct".to_string());
        };
        let fields = fields
            .iter()
            .map(|field| (field.key.clone(), field.field.clone()))
            .collect();
        Ok((support::ctor_struct(&info.name), fields))
    }

    /// The projection of one field.
    fn field(&self, typ: &TypKind, atom: &Atom) -> Res<ast::Name> {
        let key = table::key(atom);
        let (_, fields) = self.fields(typ)?;
        fields
            .into_iter()
            .find_map(|(key_field, name)| (key_field == key).then_some(name))
            .ok_or_else(|| format!("an unknown field {key}"))
    }

    /// Whether an expression of this type is a text, which Lean does not index as a list.
    fn is_text(&self, typ: &TypKind) -> bool {
        matches!(self.typs.expand(typ), TypKind::Text)
    }

    /// States that `term_base[term_idx]` exists and returns the variable naming it.
    fn idx(
        &mut self,
        typ_base: &TypKind,
        typ: &TypKind,
        term_base: Term,
        term_idx: Term,
    ) -> Res<Term> {
        let term_typ = self.typ(typ)?;
        let name_value = self.fresh("v", term_typ)?;
        let term_get = if self.is_text(typ_base) {
            Term::app(Term::Name(support::text_get()), vec![term_base, term_idx])
        } else {
            Term::Index(Box::new(term_base), Box::new(term_idx))
        };
        let term_some = Term::app_lib("some", vec![Term::Name(name_value.clone())]);
        self.side(Term::infix(Op::Eq, term_get, term_some))?;
        Ok(Term::Name(name_value))
    }

    // - Terms

    /// Translates the arguments of a call: types, then values and functions.
    fn args(&mut self, targs: &[Targ], args: &[Arg]) -> Res<Vec<Term>> {
        let mut terms = Vec::new();
        for targ in targs {
            terms.push(self.typ(&targ.node)?);
        }
        for arg in args {
            match &arg.node {
                ArgKind::Exp(exp) => terms.push(self.exp(exp)?),
                ArgKind::Def(name) => terms.push(self.arg_def(name)?),
            }
        }
        Ok(terms)
    }

    /// The Lean name a relation or function goes by in this constructor.
    fn name_call(&self, key: &str, name: &ast::Name) -> ast::Name {
        self.renames.get(key).unwrap_or(name).clone()
    }

    /// Translates a function passed as an argument, as a relation.
    fn arg_def(&mut self, name: &Name) -> Res<Term> {
        let Name::Qualified(qid) = name else { return Ok(Term::Name(self.def(name)?)) };
        let key = table::key(qid);
        let info = self
            .table
            .funcs
            .get(&key)
            .ok_or_else(|| format!("unknown function {key}"))?;
        match info.kind {
            CallKind::Defined => Ok(Term::Name(self.name_call(&format!("${key}"), &info.name))),
            // A host function relates its arguments to its value
            CallKind::Host => {
                let names: Vec<ast::Name> = (0..=info.arity)
                    .map(|_| ast::Name::var(self.names.unique(NameKind::Var, "a")))
                    .collect();
                let (name_ret, names_arg) = names.split_last().expect("a result name");
                let terms_arg = names_arg.iter().cloned().map(Term::Name).collect();
                let term_call = Term::app(Term::Name(info.name.clone()), terms_arg);
                let params = names
                    .iter()
                    .map(|name| (Term::Name(name.clone()), Term::Wild))
                    .collect();
                let body = Term::infix(Op::Eq, term_call, Term::Name(name_ret.clone()));
                Ok(Term::Lam(params, Box::new(body)))
            }
            CallKind::HostRel => Err("a relation passed as a function".to_string()),
        }
    }

    /// Translates a call to the proposition that it returns `term_ret`.
    fn call(&mut self, name: &Name, targs: &[Targ], args: &[Arg], term_ret: Term) -> Res<Term> {
        let mut terms = self.args(targs, args)?;
        let Name::Qualified(qid) = name else {
            let name_def = self.def(name)?;
            terms.push(term_ret);
            return Ok(Term::app(Term::Name(name_def), terms));
        };
        let key = table::key(qid);
        let info = self
            .table
            .funcs
            .get(&key)
            .ok_or_else(|| format!("unknown function {key}"))?;
        match info.kind {
            CallKind::Defined => {
                terms.push(term_ret);
                Ok(Term::app(Term::Name(self.name_call(&format!("${key}"), &info.name)), terms))
            }
            CallKind::Host => {
                Ok(Term::infix(Op::Eq, Term::app(Term::Name(info.name.clone()), terms), term_ret))
            }
            CallKind::HostRel => Err("a relation called as a function".to_string()),
        }
    }

    /// Translates a call inside a term, which only a host function can be.
    fn call_nested(&mut self, name: &Name, targs: &[Targ], args: &[Arg]) -> Res<Term> {
        let Name::Qualified(qid) = name else {
            return Err("a call of a function parameter inside an expression".to_string());
        };
        let key = table::key(qid);
        let info = self
            .table
            .funcs
            .get(&key)
            .ok_or_else(|| format!("unknown function {key}"))?;
        if info.kind != CallKind::Host {
            return Err("a call of a defined function inside an expression".to_string());
        }
        let terms = self.args(targs, args)?;
        Ok(Term::app(Term::Name(info.name.clone()), terms))
    }

    /// Declares the variables an iteration ranges over and binds its element variables.
    fn iterate(&mut self, kind: ScopeKind, iter: Iter, vars: &[&Var]) -> Res<Vec<Bound>> {
        if vars.is_empty() {
            return Err("an iteration over no variable".to_string());
        }
        let mut bounds = Vec::new();
        let mut scope =
            Scope { kind, vars: HashMap::new(), sides: Vec::new(), binders: Vec::new() };
        for var in vars {
            let mut iters_outer = var.iters.clone();
            iters_outer.push(iter);
            let name_outer = self.var(&var.name, &iters_outer, &var.typ)?;
            let typ = self.typ(&iterate(&var.typ, &var.iters).node)?;
            let text = name::var(&var.name, &var.iters);
            let name = ast::Name::var(self.names.unique(NameKind::Var, &text));
            scope
                .vars
                .insert((table::key(&var.name), var.iters.clone()), name.clone());
            bounds.push(Bound { name, typ, term_outer: Term::Name(name_outer) });
        }
        self.scopes.push(scope);
        Ok(bounds)
    }

    /// The hypotheses that the wholes of an iteration agree in length or presence.
    fn agree(iter: Iter, bounds: &[Bound]) -> Vec<Term> {
        let measure = match iter {
            Iter::List => "List.length",
            Iter::Opt => "Option.isSome",
        };
        bounds
            .windows(2)
            .map(|pair| {
                Term::infix(
                    Op::Eq,
                    Term::app_lib(measure, vec![pair[0].term_outer.clone()]),
                    Term::app_lib(measure, vec![pair[1].term_outer.clone()]),
                )
            })
            .collect()
    }

    /// The element variables of an iteration as one pattern, its type, and the zipped wholes.
    fn zipped(bounds: &[Bound]) -> (Term, Term, Term) {
        let names: Vec<Term> = bounds
            .iter()
            .map(|bound| Term::Name(bound.name.clone()))
            .collect();
        let typs: Vec<Term> = bounds.iter().map(|bound| bound.typ.clone()).collect();
        let outers: Vec<Term> = bounds
            .iter()
            .map(|bound| bound.term_outer.clone())
            .collect();
        let pat = nested(&names, |term, rest| Term::Tuple(vec![term, rest]));
        let typ = nested(&typs, |term, rest| Term::infix(Op::Prod, term, rest));
        let list = nested(&outers, |term, rest| Term::app_lib("List.zip", vec![term, rest]));
        (pat, typ, list)
    }

    /// Translates an iterated expression to a map over the lists it ranges over.
    fn iter(&mut self, exp_body: &Exp, exp_iter: &ExpIter) -> Res<Term> {
        let ExpIter { iter, vars } = exp_iter;
        // A variable iterated alone is the whole list or option itself
        if let ([var], ExpKind::Name(name)) = (vars.as_slice(), &exp_body.node)
            && table::key(name) == table::key(&var.name)
        {
            let mut iters_outer = var.iters.clone();
            iters_outer.push(*iter);
            return Ok(Term::Name(self.var(&var.name, &iters_outer, &var.typ)?));
        }
        let vars: Vec<&Var> = vars.iter().collect();
        let bounds = self.iterate(ScopeKind::Lambda, *iter, &vars)?;
        let term_body = self.exp(exp_body);
        self.scopes.pop();
        let term_body = term_body?;
        // Lists zipped together must be equally long
        for term in Self::agree(*iter, &bounds) {
            if self.side(term).is_err() {
                self.stats
                    .count("unchecked: lengths of lists zipped under an iterated expression");
            }
        }
        match iter {
            Iter::List => {
                let (pat, typ, list) = Self::zipped(&bounds);
                let term_fun = Term::Lam(vec![(pat, typ)], Box::new(term_body));
                Ok(Term::app_lib("List.map", vec![term_fun, list]))
            }
            Iter::Opt => {
                // The innermost option maps; the others bind
                let mut term = term_body;
                let count = bounds.len();
                for (idx, bound) in bounds.into_iter().enumerate().rev() {
                    let term_fun =
                        Term::Lam(vec![(Term::Name(bound.name), bound.typ)], Box::new(term));
                    term = if idx + 1 == count {
                        Term::app_lib("Option.map", vec![term_fun, bound.term_outer])
                    } else {
                        Term::app_lib("Option.bind", vec![bound.term_outer, term_fun])
                    };
                }
                Ok(term)
            }
        }
    }

    /// The type a path leads to.
    fn typ_path(path: &Path, typ_root: &TypKind) -> TypKind {
        match &path.node {
            PathKind::Root => typ_root.clone(),
            _ => path.note.as_ref().clone(),
        }
    }

    /// Translates the value a path leads to inside `term_root`.
    fn path_get(&mut self, term_root: &Term, typ_root: &TypKind, path: &Path) -> Res<Term> {
        match &path.node {
            PathKind::Root => Ok(term_root.clone()),
            PathKind::Dot(path_inner, atom) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let name_field = self.field(&Self::typ_path(path_inner, typ_root), atom)?;
                Ok(Term::app(Term::Name(name_field), vec![term]))
            }
            PathKind::Idx(path_inner, exp_idx) => {
                let term = self.path_get(term_root, typ_root, path_inner)?;
                let term_idx = self.exp(exp_idx)?;
                self.idx(&Self::typ_path(path_inner, typ_root), &path.note, term, term_idx)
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
                let (name_ctor, fields) = self.fields(&Self::typ_path(path_inner, typ_root))?;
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
                let is_text = self.is_text(&Self::typ_path(path_inner, typ_root));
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
                self.side(Term::infix(Op::Lt, term_idx, term_len))?;
                self.path_set(term_root, typ_root, path_inner, term_set)
            }
            PathKind::Slice(..) => Err("an update through a slice".to_string()),
        }
    }

    /// The label under which an expression form is counted.
    fn label(exp: &Exp) -> &'static str {
        match &exp.node {
            ExpKind::Bool(_) => "exp: bool",
            ExpKind::Num(_) => "exp: num",
            ExpKind::Text(_) => "exp: text",
            ExpKind::Name(_) => "exp: name",
            ExpKind::Un(..) => "exp: unary",
            ExpKind::Bin(..) => "exp: binary",
            ExpKind::Cmp(..) => "exp: compare",
            ExpKind::UpCast(..) | ExpKind::DownCast(..) | ExpKind::Sub(..) => "exp: cast",
            ExpKind::Match(..) => "exp: matches",
            ExpKind::Tuple(_) => "exp: tuple",
            ExpKind::Case(_) => "exp: case",
            ExpKind::Str(_) => "exp: struct",
            ExpKind::Opt(_) => "exp: option",
            ExpKind::List(_) => "exp: list",
            ExpKind::Cons(..) => "exp: cons",
            ExpKind::Cat(..) => "exp: concat",
            ExpKind::Mem(..) => "exp: member",
            ExpKind::Len(_) => "exp: length",
            ExpKind::Dot(..) => "exp: field",
            ExpKind::Idx(..) => "exp: index",
            ExpKind::Slice(..) => "exp: slice",
            ExpKind::Upd(..) => "exp: update",
            ExpKind::Call(..) => "exp: call",
            ExpKind::Iter(..) => "exp: iteration",
        }
    }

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
            ExpKind::Num(number) => {
                self.stats.count(Self::label(exp));
                Ok(Term::Int(num::to_int(number).to_string()))
            }
            _ => Ok(Term::app_lib("Int.ofNat", vec![self.exp(exp)?])),
        }
    }

    /// Translates expressions in order.
    pub fn exps(&mut self, exps: &[Exp]) -> Res<Vec<Term>> {
        exps.iter().map(|exp| self.exp(exp)).collect()
    }

    /// Translates an expression to a term.
    pub fn exp(&mut self, exp: &Exp) -> Res<Term> {
        self.stats.count(Self::label(exp));
        match &exp.node {
            ExpKind::Bool(value) => Ok(Term::lib(if *value { "true" } else { "false" })),
            ExpKind::Num(num::Number::Nat(nat)) => Ok(Term::Nat(nat.to_string())),
            ExpKind::Num(num::Number::Int(int)) => Ok(Term::Int(int.to_string())),
            ExpKind::Text(value) => Ok(Term::Str(value.clone())),
            ExpKind::Name(name) => Ok(Term::Name(self.var_plain(name, &exp.note)?)),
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
            // A condition used as a value is its truth value
            ExpKind::Un(UnOp::Bool(_), ..)
            | ExpKind::Bin(BinOp::Bool(_), ..)
            | ExpKind::Cmp(..)
            | ExpKind::Mem(..)
            | ExpKind::Match(..) => {
                self.stats.count("condition used as a bool value");
                let term = self.prop_inner(exp)?;
                Ok(Term::app(Term::Name(support::bool_of()), vec![term]))
            }
            ExpKind::UpCast(..) | ExpKind::DownCast(..) | ExpKind::Sub(..) => {
                Err("a cast, which pass 1 removes".to_string())
            }
            ExpKind::Tuple(exps) => Ok(Term::Tuple(self.exps(exps)?)),
            ExpKind::Case(not_exp) => {
                let (name_ctor, _) = self.ctor(&exp.note, not_exp.mixop())?;
                let terms = self.exps(not_exp.args())?;
                Ok(Term::app(Term::Name(name_ctor), terms))
            }
            ExpKind::Str(exp_fields) => {
                let (name_ctor, fields) = self.fields(&exp.note)?;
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
                let name_field = self.field(&exp_inner.note, atom)?;
                Ok(Term::app(Term::Name(name_field), vec![self.exp(exp_inner)?]))
            }
            // The element must exist: name it and say so on the side
            ExpKind::Idx(exp_base, exp_idx) => {
                let term_base = self.exp(exp_base)?;
                let term_idx = self.exp(exp_idx)?;
                self.idx(&exp_base.note, &exp.note, term_base, term_idx)
            }
            // The slice must lie inside the list
            ExpKind::Slice(exp_base, exp_idx, exp_len) => {
                let term_base = self.exp(exp_base)?;
                let term_idx = self.exp(exp_idx)?;
                let term_len = self.exp(exp_len)?;
                let term_end = Term::infix(Op::Add, term_idx.clone(), term_len.clone());
                if self.is_text(&exp_base.note) {
                    let term_bound = Term::app_lib("String.length", vec![term_base.clone()]);
                    self.side(Term::infix(Op::Le, term_end, term_bound))?;
                    return Ok(Term::app(
                        Term::Name(support::text_slice()),
                        vec![term_base, term_idx, term_len],
                    ));
                }
                let term_bound = Term::app_lib("List.length", vec![term_base.clone()]);
                self.side(Term::infix(Op::Le, term_end, term_bound))?;
                let term_drop = Term::app_lib("List.drop", vec![term_idx, term_base]);
                Ok(Term::app_lib("List.take", vec![term_len, term_drop]))
            }
            ExpKind::Upd(exp_base, path, exp_value) => {
                let term_base = self.exp(exp_base)?;
                let term_value = self.exp(exp_value)?;
                self.path_set(&term_base, &exp_base.note, path, term_value)
            }
            ExpKind::Call(name, targs, args) => self.call_nested(name, targs, args),
            ExpKind::Iter(exp_body, exp_iter) => self.iter(exp_body, exp_iter),
        }
    }

    // - Propositions

    /// Translates a test of an expression against a shape, or its negation.
    ///
    /// A case holds when some arguments build the value,
    /// and fails when no arguments do.
    fn matches(&mut self, exp: &Exp, pattern: &Pattern, is_positive: bool) -> Res<Term> {
        let term = self.exp(exp)?;
        let (eq, ne) = if is_positive { (Op::Eq, Op::Ne) } else { (Op::Ne, Op::Eq) };
        match pattern {
            Pattern::List(ListPattern::Nil) => Ok(Term::infix(eq, term, Term::List(Vec::new()))),
            Pattern::List(ListPattern::Cons) => Ok(Term::infix(ne, term, Term::List(Vec::new()))),
            Pattern::List(ListPattern::Fixed(count)) => Ok(Term::infix(
                eq,
                Term::app_lib("List.length", vec![term]),
                Term::Nat(count.to_string()),
            )),
            Pattern::Opt(OptPattern::None) => Ok(Term::infix(eq, term, Term::lib("none"))),
            Pattern::Opt(OptPattern::Some) => Ok(Term::infix(ne, term, Term::lib("none"))),
            Pattern::Case(mixop) => {
                let (name_ctor, count) = self.ctor(&exp.note, mixop)?;
                if count == 0 {
                    return Ok(Term::infix(eq, term, Term::Name(name_ctor)));
                }
                let names: Vec<ast::Name> = (0..count)
                    .map(|_| ast::Name::var(self.names.unique(NameKind::Var, "a")))
                    .collect();
                let terms = names.iter().cloned().map(Term::Name).collect();
                let binders = names
                    .into_iter()
                    .map(|name| Binder::explicit(name, Term::Wild))
                    .collect();
                let body = Box::new(Term::infix(eq, term, Term::app(Term::Name(name_ctor), terms)));
                Ok(if is_positive {
                    Term::Exists(binders, body)
                } else {
                    Term::Forall(binders, body)
                })
            }
        }
    }

    /// Translates a boolean expression to a proposition.
    fn prop_inner(&mut self, exp: &Exp) -> Res<Term> {
        match &exp.node {
            ExpKind::Bool(true) => Ok(Term::lib("True")),
            ExpKind::Bool(false) => Ok(Term::lib("False")),
            ExpKind::Un(UnOp::Bool(prim_bool::UnOp::Not), _, exp_inner) => match &exp_inner.node {
                ExpKind::Match(exp_tested, pattern) => self.matches(exp_tested, pattern, false),
                _ => Ok(Term::Not(Box::new(self.prop_inner(exp_inner)?))),
            },
            ExpKind::Bin(BinOp::Bool(op), _, exp_l, exp_r) => {
                let term_l = self.prop_inner(exp_l)?;
                let term_r = self.prop_inner(exp_r)?;
                Ok(match op {
                    prim_bool::BinOp::And => Term::infix(Op::And, term_l, term_r),
                    prim_bool::BinOp::Or => Term::infix(Op::Or, term_l, term_r),
                    prim_bool::BinOp::Impl => Term::Arrow(Box::new(term_l), Box::new(term_r)),
                    prim_bool::BinOp::Equiv => Term::infix(Op::Iff, term_l, term_r),
                })
            }
            ExpKind::Cmp(op, op_typ, exp_l, exp_r) => {
                let op = match op {
                    CmpOp::Bool(prim_bool::CmpOp::Eq) => Op::Eq,
                    CmpOp::Bool(prim_bool::CmpOp::Ne) => Op::Ne,
                    CmpOp::Num(num::CmpOp::Lt) => Op::Lt,
                    CmpOp::Num(num::CmpOp::Gt) => Op::Gt,
                    CmpOp::Num(num::CmpOp::Le) => Op::Le,
                    CmpOp::Num(num::CmpOp::Ge) => Op::Ge,
                };
                let term_l = self.operand(*op_typ, exp_l)?;
                let term_r = self.operand(*op_typ, exp_r)?;
                Ok(Term::infix(op, term_l, term_r))
            }
            ExpKind::Mem(exp_l, exp_r) => {
                Ok(Term::infix(Op::Mem, self.exp(exp_l)?, self.exp(exp_r)?))
            }
            ExpKind::Match(exp_tested, pattern) => self.matches(exp_tested, pattern, true),
            // Any other boolean is a value that must be true
            _ => Ok(Term::infix(Op::Eq, self.exp(exp)?, Term::lib("true"))),
        }
    }

    /// Translates a condition to a proposition.
    pub fn prop(&mut self, exp: &Exp) -> Res<Term> {
        self.stats.count(Self::label(exp));
        self.prop_inner(exp)
    }

    /// Translates an application of a relation to its notation arguments.
    fn rel(&mut self, qid: &QId, not_exp: &NotExp) -> Res<Term> {
        let key = table::key(qid);
        let info = self
            .table
            .rels
            .get(&key)
            .ok_or_else(|| format!("unknown relation {key}"))?;
        let name = self.name_call(&key, &info.name);
        let terms = self.exps(not_exp.args())?;
        Ok(Term::app(Term::Name(name), terms))
    }

    /// Translates an iterated premise to a statement about every element.
    fn prem_iter(&mut self, prem_iter: &IterPrem) -> Res<Vec<Term>> {
        let PremIter { iter, vars_bound, vars_bind } = &prem_iter.prem_iter;
        let mut vars: Vec<&Var> = Vec::new();
        for var in vars_bound.iter().chain(vars_bind) {
            if !vars
                .iter()
                .any(|var_seen| var_seen.name == var.name && var_seen.iters == var.iters)
            {
                vars.push(var);
            }
        }
        let bounds = self.iterate(ScopeKind::Forall, *iter, &vars)?;
        // Translate the body with the elements bound, then close its scope
        let terms_body = self.prem(&prem_iter.prem);
        let scope = self.scopes.pop().expect("the iteration opened a scope");
        let mut terms = scope.sides;
        terms.extend(terms_body?);
        let mut term_body = Term::and(terms);
        if !scope.binders.is_empty() {
            let binders = scope
                .binders
                .into_iter()
                .map(|(name, typ)| Binder::explicit(name, typ))
                .collect();
            term_body = Term::Exists(binders, Box::new(term_body));
        }
        let mut terms = Self::agree(*iter, &bounds);
        let binders: Vec<Binder> = bounds
            .iter()
            .map(|bound| Binder::explicit(bound.name.clone(), bound.typ.clone()))
            .collect();
        let term = match iter {
            // Every tuple of elements at one position satisfies the body
            Iter::List => {
                let (pat, _, list) = Self::zipped(&bounds);
                let term_mem = Term::infix(Op::Mem, pat, list);
                Term::Arrow(Box::new(term_mem), Box::new(term_body))
            }
            // The values of the options, when present, satisfy the body
            Iter::Opt => bounds.iter().rev().fold(term_body, |term, bound| {
                let term_some = Term::app_lib("some", vec![Term::Name(bound.name.clone())]);
                let term_eq = Term::infix(Op::Eq, bound.term_outer.clone(), term_some);
                Term::Arrow(Box::new(term_eq), Box::new(term))
            }),
        };
        terms.push(Term::Forall(binders, Box::new(term)));
        Ok(terms)
    }

    /// Translates one premise to the propositions it states.
    fn prem(&mut self, prem: &Prem) -> Res<Vec<Term>> {
        match &prem.node {
            PremKind::Rule(prem) => Ok(vec![self.rel(&prem.qid, &prem.not_exp)?]),
            PremKind::IfHold(prem) => Ok(vec![self.rel(&prem.qid, &prem.not_exp)?]),
            PremKind::IfNotHold(prem) => {
                self.stats.count("negated relation premise");
                Ok(vec![Term::Not(Box::new(self.rel(&prem.qid, &prem.not_exp)?))])
            }
            PremKind::If(prem) => match &prem.exp.node {
                // A function called as a condition returns true
                ExpKind::Call(name, targs, args) => {
                    self.stats.count("exp: call");
                    Ok(vec![self.call(name, targs, args, Term::lib("true"))?])
                }
                _ => Ok(vec![self.prop(&prem.exp)?]),
            },
            PremKind::Let(prem) => match &prem.exp_r.node {
                // A function called for a binding returns the pattern
                ExpKind::Call(name, targs, args) => {
                    self.stats.count("exp: call");
                    let term = self.exp(&prem.exp_l)?;
                    Ok(vec![self.call(name, targs, args, term)?])
                }
                _ => {
                    let term_r = self.exp(&prem.exp_r)?;
                    let term_l = self.exp(&prem.exp_l)?;
                    Ok(vec![Term::infix(Op::Eq, term_r, term_l)])
                }
            },
            PremKind::Iter(prem_iter) => self.prem_iter(prem_iter),
            PremKind::Debug(_) => Ok(Vec::new()),
        }
    }

    /// Translates premises to hypotheses, each after the side hypotheses it needs.
    pub fn prems<'b>(&mut self, prems: impl IntoIterator<Item = &'b Prem>) -> Res<Vec<Term>> {
        let mut terms = Vec::new();
        for prem in prems {
            let terms_prem = self.prem(prem)?;
            terms.extend(self.sides());
            terms.extend(terms_prem);
        }
        Ok(terms)
    }

    /// Merges the inputs and outputs of a relation into notation order.
    pub fn conclusion(
        input_hint: &InputHint,
        arity: usize,
        terms_input: Vec<Term>,
        terms_output: Vec<Term>,
    ) -> Vec<Term> {
        let mut terms_input = terms_input.into_iter();
        let mut terms_output = terms_output.into_iter();
        (0..arity)
            .filter_map(|idx| {
                let is_input = input_hint
                    .indices()
                    .iter()
                    .any(|idx_input| idx_input.node == idx);
                if is_input { terms_input.next() } else { terms_output.next() }
            })
            .collect()
    }
}
