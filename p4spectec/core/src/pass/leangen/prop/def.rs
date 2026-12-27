//! Inductive propositions for the relations and functions of a specification
//!
//! A relation or function is an `inductive` proposition over its inputs
//! and results, with one constructor per rule path, clause, or table row.
//! `Source` views the three definition forms alike, and `Defs` translates one:
//!
//! ```text
//! rule Cast/equal: t_a -> t_b : OK    | equal {t_a t_b : Test.type}
//!   -- Type_eq: t_a ~~ t_b                (h : Test.Type_eq t_a t_b)
//!                                         : Test.Cast t_a t_b Test.castResult.OK
//! ```
//!
//! An otherwise is stated with a negation, as the `leanprep` analysis classified it.
//! `Prior` negates a relation over the inputs alone,
//! built from the rules before the otherwise:
//!
//! ```text
//! inductive is_numericPrior : baseType → Prop        | c0 : is_numericPrior INT
//! | otherwise (h : ¬ is_numericPrior b) : is_numeric b false
//! ```
//!
//! `Success` negates the relation built from the rules before the otherwise,
//! which `prop::generate` declares first under the name `renames` gives:
//!
//! ```text
//! | ok (h : Cast_neqOk a b r) : Cast_neq a b r
//! | fail (h : ¬ ∃ r, Cast_neqOk a b r) : Cast_neq a b FAIL
//! ```

use std::collections::{HashMap, HashSet};

use crate::lang::{al::ast::*, hints::input::InputHint};

use super::super::{
    ast::{self, Binder, Constant, Ctor, Decl, DeclKind, Inductive, NameKind, Seg, Sort, Term},
    name::Names,
    table::{self, Table},
    typ::{Res, TParams, Typs},
};
use super::exp::{Ctx, Stats};

// == Sources

/// One rule path, clause, or table row.
pub struct Rule<'a> {
    /// The specification text the constructor is named after.
    pub text: String,
    /// The arguments in parameter order: input patterns and function names.
    pub args: Vec<ArgView<'a>>,
    pub prems: Vec<&'a Prem>,
    pub outputs: Vec<&'a Exp>,
}

/// An argument of a rule: an input pattern, or the name of a function parameter.
pub enum ArgView<'a> {
    Exp(&'a Exp),
    Def(&'a Name),
}

/// How the inputs and results of a definition are laid out.
pub enum Layout<'a> {
    /// A relation: notation positions, the hinted ones being inputs.
    Rel { not_typ: &'a NotTyp, input_hint: &'a InputHint },
    /// A function: type parameters, parameters, then the result.
    Func { tparams: &'a [TParam], params: &'a [Param], typ: &'a Typ },
}

/// A relation, function, or table as rules.
pub struct Source<'a> {
    /// The printed specification name, `Mod#id`.
    pub text: String,
    /// The key the definition is renamed by: a function has a `$` in front.
    pub key: String,
    pub layout: Layout<'a>,
    pub rules: Vec<Rule<'a>>,
    pub rule_else: Option<Rule<'a>>,
}

/// The arguments of a clause or row.
fn args_view(args: &[Arg]) -> Vec<ArgView<'_>> {
    args.iter()
        .map(|arg| match &arg.node {
            ArgKind::Exp(exp) => ArgView::Exp(exp),
            ArgKind::Def(name) => ArgView::Def(name),
        })
        .collect()
}

/// A rule path as a rule: the group's match followed by the path.
fn rule_of_path<'a>(id_group: &Id, rule_match: &'a RuleMatch, rule_path: &'a RulePath) -> Rule<'a> {
    // Name the constructor after the group, and the path when it differs
    let text = if rule_path.id.node == id_group.node {
        id_group.node.to_string()
    } else {
        format!("{}_{}", id_group.node, rule_path.id.node)
    };
    Rule {
        text,
        args: rule_match.exps_input.iter().map(ArgView::Exp).collect(),
        prems: rule_match.prems.iter().chain(&rule_path.prems).collect(),
        outputs: rule_path.res.iter().collect(),
    }
}

impl<'a> Source<'a> {
    /// Views a definition with rules; a type or host definition has none.
    pub fn new(def: &'a Def) -> Option<Self> {
        match &def.node {
            DefKind::Rel(RelDef::Defined(rel)) => {
                let rules =
                    rel.rule_groups
                        .iter()
                        .flat_map(|group| {
                            let group = &group.node;
                            group.rule_paths.iter().map(|rule_path| {
                                rule_of_path(&group.id, &group.rule_match, rule_path)
                            })
                        })
                        .collect();
                let rule_else = rel.else_group.as_ref().map(|group| {
                    let group = &group.node;
                    rule_of_path(&group.id, &group.rule_match, &group.rule_path)
                });
                let text = table::key(&rel.qid);
                Some(Source {
                    key: text.clone(),
                    text,
                    layout: Layout::Rel { not_typ: &rel.not_typ, input_hint: &rel.input_hint },
                    rules,
                    rule_else,
                })
            }
            DefKind::MetaFunc(MetaFuncDef::Defined(func)) => {
                let rule = |text: String, clause: &'a ClauseKind| Rule {
                    text,
                    args: args_view(&clause.args),
                    prems: clause.prems.iter().collect(),
                    outputs: vec![&clause.ret],
                };
                let rules = func
                    .clauses
                    .iter()
                    .enumerate()
                    .map(|(idx, clause)| rule(format!("c{idx}"), &clause.node))
                    .collect();
                let rule_else = func
                    .else_clause
                    .as_ref()
                    .map(|clause| rule(String::from("otherwise"), &clause.node.clause));
                let text = table::key(&func.qid);
                Some(Source {
                    key: format!("${text}"),
                    text,
                    layout: Layout::Func {
                        tparams: &func.tparams,
                        params: &func.params,
                        typ: &func.typ,
                    },
                    rules,
                    rule_else,
                })
            }
            DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
                let rules = func
                    .table_rows
                    .iter()
                    .enumerate()
                    .map(|(idx, row)| Rule {
                        text: format!("r{idx}"),
                        args: args_view(&row.node.args),
                        prems: row.node.prems.iter().collect(),
                        outputs: vec![&row.node.ret],
                    })
                    .collect();
                let text = table::key(&func.qid);
                Some(Source {
                    key: format!("${text}"),
                    text,
                    layout: Layout::Func { tparams: &[], params: &func.params, typ: &func.typ },
                    rules,
                    rule_else: None,
                })
            }
            _ => None,
        }
    }
}

// == Signatures

/// The Lean type of a function parameter: a value type, or a relation for a function.
fn param(typs: &Typs<'_>, tparams: &TParams, param_func: &Param) -> Res<Term> {
    let inline = HashSet::new();
    match &param_func.node {
        ParamKind::Exp(typ) => typs.term(tparams, &inline, &typ.node),
        ParamKind::Def(_, tparams_param, params, typ_ret) => {
            if !tparams_param.is_empty() {
                return Err("a function parameter with type parameters".to_string());
            }
            let mut terms = params
                .iter()
                .map(|param_inner| param(typs, tparams, param_inner))
                .collect::<Res<Vec<_>>>()?;
            terms.push(typs.term(tparams, &inline, &typ_ret.node)?);
            Ok(Term::arrows(terms, Term::Sort(Sort::Prop)))
        }
    }
}

/// The input types and result types of a definition, with its type parameters bound.
///
/// Returns the binders of the type parameters, the types of the inputs
/// in argument order, and the types of the results.
fn signature(typs: &Typs<'_>, layout: &Layout<'_>) -> Res<(Vec<Binder>, Vec<Term>, Vec<Term>)> {
    let inline = HashSet::new();
    match layout {
        Layout::Rel { not_typ, input_hint } => {
            let tparams = TParams::new();
            let mut terms_input = Vec::new();
            let mut terms_output = Vec::new();
            for (idx, typ) in not_typ.node.args().iter().enumerate() {
                let term = typs.term(&tparams, &inline, &typ.node)?;
                let is_input = input_hint
                    .indices()
                    .iter()
                    .any(|idx_input| idx_input.node == idx);
                if is_input { terms_input.push(term) } else { terms_output.push(term) }
            }
            Ok((Vec::new(), terms_input, terms_output))
        }
        Layout::Func { tparams, params, typ } => {
            let mut names = Names::new(typs.table.roots.iter().cloned());
            let mut names_tparam = TParams::new();
            let mut binders = Vec::new();
            for tparam in *tparams {
                let name = ast::Name::var(names.unique(NameKind::Var, &tparam.node));
                binders.push(Binder::explicit(name.clone(), Term::Sort(Sort::Type)));
                names_tparam.insert(table::key(tparam), name);
            }
            let terms_input = params
                .iter()
                .map(|param_func| param(typs, &names_tparam, param_func))
                .collect::<Res<Vec<_>>>()?;
            let term_output = typs.term(&names_tparam, &inline, &typ.node)?;
            Ok((binders, terms_input, vec![term_output]))
        }
    }
}

/// The type of an inductive proposition over the given argument types.
fn typ_prop(binders: Vec<Binder>, terms: Vec<Term>) -> Term {
    let typ = Term::arrows(terms, Term::Sort(Sort::Prop));
    if binders.is_empty() { typ } else { Term::Forall(binders, Box::new(typ)) }
}

/// The type of a definition as a proposition over its inputs and results.
pub fn typ_of(typs: &Typs<'_>, source: &Source<'_>) -> Res<Term> {
    let (binders, mut terms, terms_output) = signature(typs, &source.layout)?;
    terms.extend(terms_output);
    Ok(typ_prop(binders, terms))
}

/// The type of an extern relation as a proposition over its notation arguments.
pub fn typ_of_rel(typs: &Typs<'_>, not_typ: &NotTyp) -> Res<Term> {
    let inline = HashSet::new();
    let terms = not_typ
        .node
        .args()
        .iter()
        .map(|typ| typs.term(&TParams::new(), &inline, &typ.node))
        .collect::<Res<Vec<_>>>()?;
    Ok(Term::arrows(terms, Term::Sort(Sort::Prop)))
}

// == Constructors

/// How the otherwise of a definition is stated.
pub enum Else<'a> {
    /// Leave the otherwise out: the definition is the rules before it.
    Without,
    /// Negate the given relation over the inputs.
    Prior(&'a ast::Name),
    /// The definition is the given relation, or the otherwise when it has no result.
    Success(&'a ast::Name),
}

/// The inputs and results of one constructor.
struct Head {
    /// The type parameters, in order.
    names_tparam: Vec<ast::Name>,
    /// The type parameters as terms.
    terms_tparam: Vec<Term>,
    /// The inputs in argument order.
    terms_input: Vec<Term>,
}

/// The translator of the relations and functions of one specification.
pub struct Defs<'a> {
    pub typs: &'a Typs<'a>,
    pub table: &'a Table,
    pub stats: &'a mut Stats,
    /// Relations and functions that go by another name, by `Source::key`.
    pub renames: &'a HashMap<String, ast::Name>,
    inline: HashSet<String>,
}

impl<'a> Defs<'a> {
    /// A translator over the given tables.
    pub fn new(
        typs: &'a Typs<'a>,
        renames: &'a HashMap<String, ast::Name>,
        stats: &'a mut Stats,
    ) -> Self {
        Defs { typs, table: typs.table, stats, renames, inline: HashSet::new() }
    }

    /// Opens a context for one rule and translates its inputs.
    fn head(&mut self, source: &Source<'_>, rule: &Rule<'_>) -> Res<(Ctx<'_>, Head)> {
        let keys_tparam: Vec<String> = match &source.layout {
            Layout::Rel { .. } => Vec::new(),
            Layout::Func { tparams, .. } => tparams.iter().map(table::key).collect(),
        };
        let mut ctx = Ctx::new(self.typs, &self.inline, self.renames, self.stats, &keys_tparam);
        let names_tparam: Vec<ast::Name> = keys_tparam
            .iter()
            .map(|key| ctx.tparams[key].clone())
            .collect();
        let terms_tparam = names_tparam.iter().cloned().map(Term::Name).collect();
        // Translate the arguments in parameter order: values and function parameters
        let mut terms_input = Vec::new();
        for (idx, arg) in rule.args.iter().enumerate() {
            match arg {
                ArgView::Exp(exp) => terms_input.push(ctx.exp(exp)?),
                ArgView::Def(name) => {
                    let Layout::Func { params, .. } = &source.layout else {
                        return Err("a function argument of a relation".to_string());
                    };
                    let param_func = params.get(idx).ok_or_else(|| {
                        "a clause with more arguments than parameters".to_string()
                    })?;
                    let typ = param(self.typs, &ctx.tparams, param_func)?;
                    terms_input.push(Term::Name(ctx.bind_def(name, typ)));
                }
            }
        }
        Ok((ctx, Head { names_tparam, terms_tparam, terms_input }))
    }

    /// Applies a relation to type parameters, inputs, and results in its own order.
    fn applied(
        source: &Source<'_>,
        name: &ast::Name,
        head: &Head,
        terms_output: Option<Vec<Term>>,
    ) -> Term {
        let mut terms = head.terms_tparam.clone();
        match (&source.layout, terms_output) {
            (Layout::Rel { not_typ, input_hint }, Some(terms_output)) => {
                terms.extend(Ctx::conclusion(
                    input_hint,
                    not_typ.node.arity(),
                    head.terms_input.clone(),
                    terms_output,
                ));
            }
            (_, terms_output) => {
                terms.extend(head.terms_input.iter().cloned());
                terms.extend(terms_output.into_iter().flatten());
            }
        }
        Term::app(Term::Name(name.clone()), terms)
    }

    /// Closes a context into a constructor with the given hypotheses and conclusion.
    fn ctor(
        ctx: &mut Ctx<'_>,
        head: &Head,
        name: ast::Name,
        doc: Option<String>,
        hyps: Vec<Term>,
        typ: Term,
    ) -> Ctor {
        let mut binders = Vec::new();
        for hyp in hyps {
            binders.push(Binder::explicit(ctx.hyp(), hyp));
        }
        let mut binders_ctor: Vec<Binder> = head
            .names_tparam
            .iter()
            .map(|name_tparam| Binder::implicit(name_tparam.clone(), Term::Sort(Sort::Type)))
            .collect();
        binders_ctor.extend(ctx.binders_top());
        binders_ctor.extend(binders);
        Ctor { doc, name, binders: binders_ctor, typ }
    }

    /// Translates one ordinary rule to a constructor of `name`.
    fn rule_ctor(
        &mut self,
        source: &Source<'_>,
        name: &ast::Name,
        names: &mut Names,
        rule: &Rule<'_>,
    ) -> Res<Ctor> {
        let (mut ctx, head) = self.head(source, rule)?;
        let mut hyps = ctx.prems(rule.prems.iter().copied())?;
        let terms_output = rule
            .outputs
            .iter()
            .map(|exp| ctx.exp(exp))
            .collect::<Res<Vec<_>>>()?;
        hyps.extend(ctx.sides());
        let typ = Self::applied(source, name, &head, Some(terms_output));
        let name_ctor = name.member(NameKind::Ctor, names.unique(NameKind::Ctor, &rule.text));
        Ok(Self::ctor(&mut ctx, &head, name_ctor, None, hyps, typ))
    }

    /// Translates a definition to an inductive proposition named `name`.
    pub fn inductive(
        &mut self,
        source: &Source<'_>,
        name: &ast::Name,
        otherwise: Else<'_>,
    ) -> Res<Decl> {
        let typ = typ_of(self.typs, source)?;
        let mut names = Names::default();
        let mut ctors = Vec::new();
        match (&otherwise, &source.rule_else) {
            // The relation of the earlier rules decides everything but the otherwise
            (Else::Success(name_ok), Some(rule_else)) => {
                ctors.push(self.ctor_ok(source, name, name_ok, &mut names)?);
                ctors.push(self.ctor_else(source, name, rule_else, &otherwise, &mut names)?);
            }
            (_, rule_else) => {
                for rule in &source.rules {
                    ctors.push(self.rule_ctor(source, name, &mut names, rule)?);
                }
                if let (Else::Prior(_), Some(rule_else)) = (&otherwise, rule_else) {
                    ctors.push(self.ctor_else(source, name, rule_else, &otherwise, &mut names)?);
                }
            }
        }
        Ok(Decl::new(DeclKind::Inductive(Inductive {
            name: name.clone(),
            params: Vec::new(),
            typ,
            ctors,
            derives: Vec::new(),
        })))
    }

    /// The constructor that takes over every result of the earlier rules.
    fn ctor_ok(
        &mut self,
        source: &Source<'_>,
        name: &ast::Name,
        name_ok: &ast::Name,
        names: &mut Names,
    ) -> Res<Ctor> {
        let (binders_tparam, typs_input, typs_output) = signature(self.typs, &source.layout)?;
        let mut names_var = Names::new(self.table.roots.iter().cloned());
        let mut binders: Vec<Binder> = binders_tparam
            .into_iter()
            .map(|binder| Binder::implicit(binder.name, binder.typ))
            .collect();
        let names_tparam: Vec<ast::Name> =
            binders.iter().map(|binder| binder.name.clone()).collect();
        let terms_tparam = names_tparam.iter().cloned().map(Term::Name).collect();
        let mut vars = |typs: Vec<Term>, base: &str, binders: &mut Vec<Binder>| -> Vec<Term> {
            typs.into_iter()
                .map(|typ| {
                    let name_var = ast::Name::var(names_var.unique(NameKind::Var, base));
                    binders.push(Binder::implicit(name_var.clone(), typ));
                    Term::Name(name_var)
                })
                .collect()
        };
        let terms_input = vars(typs_input, "a", &mut binders);
        let terms_output = vars(typs_output, "r", &mut binders);
        let head = Head { names_tparam, terms_tparam, terms_input };
        let hyp = Self::applied(source, name_ok, &head, Some(terms_output.clone()));
        let name_hyp = ast::Name::var(Seg::new("h"));
        binders.push(Binder::explicit(name_hyp, hyp));
        Ok(Ctor {
            doc: None,
            name: name.member(NameKind::Ctor, names.unique(NameKind::Ctor, "ok")),
            binders,
            typ: Self::applied(source, name, &head, Some(terms_output)),
        })
    }

    /// Translates the otherwise to a constructor guarded by a negation.
    fn ctor_else(
        &mut self,
        source: &Source<'_>,
        name: &ast::Name,
        rule: &Rule<'_>,
        otherwise: &Else<'_>,
        names: &mut Names,
    ) -> Res<Ctor> {
        let (binders_tparam, _, typs_output) = signature(self.typs, &source.layout)?;
        let mut names_var = Names::new(self.table.roots.iter().cloned());
        let (mut ctx, head) = self.head(source, rule)?;
        let hyp_not = match otherwise {
            // No earlier rule applies to the inputs
            Else::Prior(name_prior) => Self::applied(source, name_prior, &head, None),
            // The earlier rules give no result for the inputs
            Else::Success(name_ok) => {
                // The result types mention the type parameters by the signature's names
                let renamed: HashMap<ast::Name, Term> = binders_tparam
                    .iter()
                    .map(|binder| binder.name.clone())
                    .zip(head.terms_tparam.iter().cloned())
                    .collect();
                let mut binders = Vec::new();
                let mut terms_output = Vec::new();
                for mut typ in typs_output {
                    typ.names_mut(&mut |name_typ| {
                        if let Some(Term::Name(name_new)) = renamed.get(name_typ) {
                            *name_typ = name_new.clone();
                        }
                    });
                    let name_var = ast::Name::var(names_var.unique(NameKind::Var, "r'"));
                    binders.push(Binder::explicit(name_var.clone(), typ));
                    terms_output.push(Term::Name(name_var));
                }
                let body = Self::applied(source, name_ok, &head, Some(terms_output));
                Term::Exists(binders, Box::new(body))
            }
            Else::Without => return Err("an otherwise that is left out".to_string()),
        };
        let mut hyps = vec![Term::Not(Box::new(hyp_not))];
        hyps.extend(ctx.prems(rule.prems.iter().copied())?);
        let terms_output = rule
            .outputs
            .iter()
            .map(|exp| ctx.exp(exp))
            .collect::<Res<Vec<_>>>()?;
        hyps.extend(ctx.sides());
        let typ = Self::applied(source, name, &head, Some(terms_output));
        let name_ctor = name.member(NameKind::Ctor, names.unique(NameKind::Ctor, &rule.text));
        Ok(Self::ctor(&mut ctx, &head, name_ctor, None, hyps, typ))
    }

    /// Declares the relation that holds of the inputs an earlier rule applies to.
    ///
    /// A premise for which `is_dropped` holds leads back to the definition
    /// and is left out: such a premise is assumed to conclude.
    pub fn prior(
        &mut self,
        source: &Source<'_>,
        name_prior: &ast::Name,
        is_dropped: &dyn Fn(&Prem) -> bool,
    ) -> Res<(Decl, usize)> {
        let (binders, terms_input, _) = signature(self.typs, &source.layout)?;
        let mut names = Names::default();
        let mut ctors = Vec::new();
        let mut count_dropped = 0;
        for rule in &source.rules {
            let (mut ctx, head) = self.head(source, rule)?;
            let prems: Vec<&Prem> = rule
                .prems
                .iter()
                .copied()
                .filter(|prem| !is_dropped(prem))
                .collect();
            let count = rule.prems.len() - prems.len();
            count_dropped += count;
            let mut hyps = ctx.prems(prems)?;
            hyps.extend(ctx.sides());
            let typ = Self::applied(source, name_prior, &head, None);
            let name_ctor =
                name_prior.member(NameKind::Ctor, names.unique(NameKind::Ctor, &rule.text));
            // Say where the assumption that a recursion concludes is used
            let doc = (count > 0).then(|| {
                format!("assumes that {count} premise(s) leading back to {} conclude", source.text)
            });
            ctors.push(Self::ctor(&mut ctx, &head, name_ctor, doc, hyps, typ));
        }
        let decl = Decl::new(DeclKind::Inductive(Inductive {
            name: name_prior.clone(),
            params: Vec::new(),
            typ: typ_prop(binders, terms_input),
            ctors,
            derives: Vec::new(),
        }));
        Ok((decl, count_dropped))
    }
}

/// Declares a definition as an axiom of its type, for one that has no translation.
pub fn axiom(typs: &Typs<'_>, source: &Source<'_>, name: &ast::Name) -> Res<Decl> {
    let typ = typ_of(typs, source)?;
    Ok(Decl::new(DeclKind::Axiom(Constant { name: name.clone(), typ })))
}
