//! Interaction trees for the `hint(itree)` definitions of a structured specification
//!
//! Three layers, each in files of its own:
//! the signature `Exec.Req`, with one request per definition,
//! `| width : Test.type → Exec.Req_Test Nat`;
//! the bodies, `def Exec.Test_width (call : ∀ {A}, Exec.Req A → OptionT m A) t`,
//! which ask for other definitions with `call` and never name another body;
//! and the tie `Exec.handle`, which answers each request with its body.
//!
//! The requests of one module are a type of their own, `Exec.Req_Test`,
//! and `Exec.Req` has one constructor per such group:
//! Lean cannot run a type with more than a few hundred constructors.
//!
//! `plan` names the requests, and `generate` declares the layers.
//! An extern relation or function is a request `Exec.handle` passes to the host,
//! and so is a definition whose body has no Lean form.

mod exp;
mod instr;

use std::collections::{HashMap, HashSet};

use crate::lang::sl::ast::{
    self as sl, DefKind, ElseBlock, Exp, Id, Instr, MetaFuncDef, Param, ParamKind, RelDef,
    RelSignature, Spec, TParam, Typ,
};

use crate::pass::leanprep::hint::Targets;

use super::{
    Block, Layer, Record,
    ast::{
        self, Arm, Binder, BinderKind, Ctor, Decl, DeclKind, Def, DefKeyword, Inductive, ModPath,
        NameKind, Op, Seg, Sort, Term,
    },
    name::Names,
    print,
    prop::exp::Stats,
    table::{self, Table},
    typ::{Res, TParams, Typs},
};
use exp::Ctx;

/// The namespace of the generated requests, bodies, and handler.
pub const NAMESPACE: &str = "Exec";

/// The most requests one group holds, well under what Lean can run.
const SIZE_GROUP: usize = 128;

/// The request of one definition.
pub struct Req {
    /// The constructor of the group's request type.
    pub ctor: ast::Name,
    /// The group that holds the request.
    pub group: usize,
    /// The body that answers the request; none when the host answers it.
    pub body: Option<ast::Name>,
    pub count_tparams: usize,
    pub count_params: usize,
}

/// The requests of one module, or of a part of a large one.
pub struct Group {
    /// The type of the group's requests, indexed by the type of their answers.
    pub name_typ: ast::Name,
    /// The constructor of `Exec.Req` that holds a request of the group.
    pub ctor: ast::Name,
    pub name_handle: ast::Name,
}

/// The requests of a specification, by `Mod#id` for a relation and `$Mod#id` for a function.
pub struct Reqs {
    /// The type of all requests, indexed by the type of their answers.
    pub name_typ: ast::Name,
    pub name_handle: ast::Name,
    pub groups: Vec<Group>,
    pub by_key: HashMap<String, Req>,
    /// The builtins Lean has only an axiom for, which the host answers.
    pub hosted: HashSet<String>,
}

impl Reqs {
    /// The request of a definition applied to its arguments.
    pub fn term(&self, req: &Req, terms: Vec<Term>) -> Term {
        let term_group = Term::app(Term::Name(req.ctor.clone()), terms);
        Term::app(Term::Name(self.groups[req.group].ctor.clone()), vec![term_group])
    }
}

// == Definitions

/// A parameter of a definition.
enum ParamView<'s> {
    /// A value of a type, bound to a variable or matched against a pattern.
    Exp(&'s Typ, Option<&'s Exp>),
    /// A function, with its parameters and its result type.
    Def(&'s Id, bool, &'s [Param], &'s Typ),
}

/// A relation or function as a request and the instructions that answer it.
struct View<'s> {
    key: String,
    /// The printed specification name, `Mod#id`.
    source: String,
    kind: &'static str,
    tparams: &'s [TParam],
    params: Vec<ParamView<'s>>,
    typs_ret: Vec<&'s Typ>,
    /// The alternatives of the body; none for an extern definition.
    instrs: Option<Vec<&'s Instr>>,
    block_else: Option<&'s ElseBlock>,
}

/// The inputs and outputs of a relation's notation, as types.
fn typs_rel(rel_signature: &RelSignature) -> (Vec<&Typ>, Vec<&Typ>) {
    let mut typs_input = Vec::new();
    let mut typs_output = Vec::new();
    for (idx, typ) in rel_signature.not_typ.node.args().iter().enumerate() {
        let is_input = rel_signature
            .input_hint
            .indices()
            .iter()
            .any(|idx_input| idx_input.node == idx);
        if is_input { typs_input.push(typ) } else { typs_output.push(typ) }
    }
    (typs_input, typs_output)
}

/// Views the parameters of a function.
fn params_func(params: &[Param]) -> Vec<ParamView<'_>> {
    params
        .iter()
        .map(|param| match &param.node {
            ParamKind::Exp(typ, exp) => ParamView::Exp(typ, Some(exp)),
            ParamKind::Def(id, tparams, params, typ) => {
                ParamView::Def(id, !tparams.is_empty(), params, typ)
            }
        })
        .collect()
}

/// Views a definition that takes requests, with the key its callers use.
///
/// `hosted` names the builtins that are requests to the host.
fn view<'s>(def: &'s sl::Def, hosted: &HashSet<String>) -> Option<View<'s>> {
    match &def.node {
        DefKind::Typ(_) | DefKind::Var(_) => None,
        DefKind::Rel(RelDef::Extern(rel)) => {
            let (typs_input, typs_ret) = typs_rel(&rel.rel_signature);
            Some(View {
                key: table::key(&rel.qid),
                source: table::key(&rel.qid),
                kind: "extern",
                tparams: &[],
                params: typs_input
                    .into_iter()
                    .map(|typ| ParamView::Exp(typ, None))
                    .collect(),
                typs_ret,
                instrs: None,
                block_else: None,
            })
        }
        DefKind::Rel(RelDef::Defined(rel)) => {
            let (typs_input, typs_ret) = typs_rel(&rel.rel_signature);
            Some(View {
                key: table::key(&rel.qid),
                source: table::key(&rel.qid),
                kind: "tree relation",
                tparams: &[],
                params: typs_input
                    .into_iter()
                    .zip(&rel.exps_input)
                    .map(|(typ, exp)| ParamView::Exp(typ, Some(exp)))
                    .collect(),
                typs_ret,
                instrs: Some(rel.block.instrs.iter().collect()),
                block_else: rel.block_else.as_ref(),
            })
        }
        // A builtin is a Lean function, unless Lean has only an axiom for it
        DefKind::MetaFunc(MetaFuncDef::Builtin(func)) => {
            hosted.contains(&table::key(&func.qid)).then(|| View {
                key: format!("${}", table::key(&func.qid)),
                source: table::key(&func.qid),
                kind: "builtin",
                tparams: &func.tparams,
                params: params_func(&func.params),
                typs_ret: vec![&func.typ],
                instrs: None,
                block_else: None,
            })
        }
        DefKind::MetaFunc(MetaFuncDef::Extern(func)) => Some(View {
            key: format!("${}", table::key(&func.qid)),
            source: table::key(&func.qid),
            kind: "extern",
            tparams: &func.tparams,
            params: params_func(&func.params),
            typs_ret: vec![&func.typ],
            instrs: None,
            block_else: None,
        }),
        // The rows of a table are alternatives tried in order
        DefKind::MetaFunc(MetaFuncDef::Table(func)) => Some(View {
            key: format!("${}", table::key(&func.qid)),
            source: table::key(&func.qid),
            kind: "tree function",
            tparams: &[],
            params: params_func(&func.params),
            typs_ret: vec![&func.typ],
            instrs: Some(
                func.table_rows
                    .iter()
                    .flat_map(|row| &row.block.instrs)
                    .collect(),
            ),
            block_else: None,
        }),
        DefKind::MetaFunc(MetaFuncDef::Defined(func)) => Some(View {
            key: format!("${}", table::key(&func.qid)),
            source: table::key(&func.qid),
            kind: "tree function",
            tparams: &func.tparams,
            params: params_func(&func.params),
            typs_ret: vec![&func.typ],
            instrs: Some(func.block.instrs.iter().collect()),
            block_else: func.block_else.as_ref(),
        }),
    }
}

/// The views of the definitions that get a request, with their modules.
fn views<'s>(
    spec: &'s Spec,
    targets: &Targets,
    hosted: &HashSet<String>,
) -> Vec<(&'s str, View<'s>)> {
    let mut views = Vec::new();
    for module in spec {
        for def in &module.defs {
            let Some(view) = view(def, hosted) else { continue };
            // The host's own always get one; a definition needs `hint(itree)`
            let is_wanted = view.instrs.is_none()
                || targets.get(&view.source).is_some_and(|target| target.itree);
            if is_wanted {
                views.push((module.modid.node.as_ref(), view));
            }
        }
    }
    views
}

// == Names

/// Names the request types, the handlers, and each request and body.
pub fn plan(spec: &Spec, table: &mut Table, targets: &Targets, hosted: HashSet<String>) -> Reqs {
    // Keep local variables apart from the namespace
    table.roots.push(String::from(NAMESPACE));
    let name_space = ast::Name {
        module: ModPath::default(),
        kind: NameKind::Typ,
        path: vec![Seg::new(NAMESPACE)],
    };
    let name_typ = name_space.member(NameKind::Typ, Seg::new("Req"));
    let name_handle = name_space.member(NameKind::Func, Seg::new("handle"));
    let mut groups: Vec<Group> = Vec::new();
    // The open group of each module and how many requests it holds
    let mut groups_open: HashMap<&str, (usize, usize)> = HashMap::new();
    let mut counts_module: HashMap<&str, usize> = HashMap::new();
    let mut by_key = HashMap::new();
    for (text_module, view) in views(spec, targets, &hosted) {
        let text_id = view
            .source
            .rsplit_once('#')
            .map_or(view.source.as_str(), |(_, text_id)| text_id);
        // Open a group for the module, or a further one when the last is full
        let group = match groups_open.get_mut(text_module) {
            Some((group, count)) if *count < SIZE_GROUP => {
                *count += 1;
                *group
            }
            _ => {
                let count_module = counts_module.entry(text_module).or_default();
                let text_group = match *count_module {
                    0 => text_module.to_string(),
                    count => format!("{text_module}_{count}"),
                };
                *count_module += 1;
                let prefix = format!("{NAMESPACE}.");
                let seg_typ =
                    table
                        .names
                        .unique_in(&prefix, NameKind::Typ, &format!("Req_{text_group}"));
                let seg_handle =
                    table
                        .names
                        .unique_in(&prefix, NameKind::Func, &format!("handle_{text_group}"));
                let seg_ctor = table.names.unique_in(
                    &format!("{NAMESPACE}.Req."),
                    NameKind::Ctor,
                    &text_group,
                );
                groups.push(Group {
                    name_typ: name_space.member(NameKind::Typ, seg_typ),
                    ctor: name_typ.member(NameKind::Ctor, seg_ctor),
                    name_handle: name_space.member(NameKind::Func, seg_handle),
                });
                groups_open.insert(text_module, (groups.len() - 1, 1));
                groups.len() - 1
            }
        };
        let name_group = &groups[group].name_typ;
        let seg_ctor = table.names.unique_in(
            &format!("{}.", print::name(name_group)),
            NameKind::Ctor,
            text_id,
        );
        let ctor = name_group.member(NameKind::Ctor, seg_ctor);
        // A body is `Exec.Mod_id`: under `Exec.Mod` it would hide `Mod.id` from itself
        let body = view.instrs.as_ref().map(|_| {
            let seg_body = table.names.unique_in(
                &format!("{NAMESPACE}."),
                NameKind::Func,
                &format!("{text_module}_{text_id}"),
            );
            name_space.member(NameKind::Func, seg_body)
        });
        let req = Req {
            ctor,
            group,
            body,
            count_tparams: view.tparams.len(),
            count_params: view.params.len(),
        };
        by_key.insert(view.key, req);
    }
    Reqs { name_typ, name_handle, groups, by_key, hosted }
}

// == Types

/// The answer type of a request: the result, a tuple of results, or the unit.
fn typ_ret(typs: &Typs<'_>, tparams: &TParams, view: &View<'_>) -> Res<Term> {
    let inline = Default::default();
    let mut terms = view
        .typs_ret
        .iter()
        .map(|typ| typs.term(tparams, &inline, &typ.node))
        .collect::<Res<Vec<_>>>()?;
    let Some(term_last) = terms.pop() else { return Ok(Term::lib("Unit")) };
    Ok(terms
        .into_iter()
        .rev()
        .fold(term_last, |term_rest, term| Term::infix(Op::Prod, term, term_rest)))
}

/// The Lean type of a parameter; a function parameter builds a request.
fn typ_param(typs: &Typs<'_>, reqs: &Reqs, tparams: &TParams, param: &ParamView<'_>) -> Res<Term> {
    let inline = Default::default();
    match param {
        ParamView::Exp(typ, _) => typs.term(tparams, &inline, &typ.node),
        ParamView::Def(_, true, ..) => Err("a function parameter with type parameters".to_string()),
        ParamView::Def(_, false, params, typ) => {
            let mut terms = Vec::new();
            for param in *params {
                match &param.node {
                    ParamKind::Exp(typ, _) => terms.push(typs.term(tparams, &inline, &typ.node)?),
                    ParamKind::Def(..) => {
                        return Err("a function parameter that takes a function".to_string());
                    }
                }
            }
            let term_answer = typs.term(tparams, &inline, &typ.node)?;
            let term_req = Term::app(Term::Name(reqs.name_typ.clone()), vec![term_answer]);
            Ok(Term::arrows(terms, term_req))
        }
    }
}

/// The binders of the type parameters: each type with its equality test.
fn binders_tparam(names: &mut Names, view: &View<'_>) -> (TParams, Vec<Binder>) {
    let mut tparams = TParams::new();
    let mut binders = Vec::new();
    for tparam in view.tparams {
        let name = ast::Name::var(names.unique(NameKind::Var, &tparam.node));
        let name_beq = ast::Name::var(names.unique(NameKind::Var, &format!("beq_{}", tparam.node)));
        binders.push(Binder::explicit(name.clone(), Term::Sort(Sort::Type)));
        binders
            .push(Binder::explicit(name_beq, Term::app_lib("BEq", vec![Term::Name(name.clone())])));
        tparams.insert(table::key(tparam), name);
    }
    (tparams, binders)
}

/// Declares the request of a definition: its parameters and its answer type.
fn ctor(typs: &Typs<'_>, reqs: &Reqs, view: &View<'_>) -> Res<Ctor> {
    let mut names = Names::new(typs.table.roots.iter().cloned());
    let (tparams, binders) = binders_tparam(&mut names, view);
    let terms = view
        .params
        .iter()
        .map(|param| typ_param(typs, reqs, &tparams, param))
        .collect::<Res<Vec<_>>>()?;
    let term_answer = typ_ret(typs, &tparams, view)?;
    let req = &reqs.by_key[&view.key];
    let name_group = reqs.groups[req.group].name_typ.clone();
    let term_req = Term::app(Term::Name(name_group), vec![term_answer]);
    Ok(Ctor { doc: None, name: req.ctor.clone(), binders, typ: Term::arrows(terms, term_req) })
}

// == Bodies

/// The type of the function that asks for a request: `∀ {α : Type}, Exec.Req α → OptionT m α`.
fn typ_call(reqs: &Reqs, name_monad: &ast::Name, name_answer: &ast::Name) -> Term {
    let term_answer = Term::Name(name_answer.clone());
    let term_req = Term::app(Term::Name(reqs.name_typ.clone()), vec![term_answer.clone()]);
    let term_run = Term::app_lib("OptionT", vec![Term::Name(name_monad.clone()), term_answer]);
    Term::Forall(
        vec![Binder::implicit(name_answer.clone(), Term::Sort(Sort::Type))],
        Box::new(Term::Arrow(Box::new(term_req), Box::new(term_run))),
    )
}

/// The binders every body starts with: the monad and its laws.
///
/// The monad is `Type → Type _`:
/// a tree over requests is one level above its answers, and `Option` is not.
fn binders_monad(name_monad: &ast::Name) -> Vec<Binder> {
    let typ_monad =
        Term::Arrow(Box::new(Term::Sort(Sort::Type)), Box::new(Term::Sort(Sort::TypeAny)));
    vec![
        Binder::implicit(name_monad.clone(), typ_monad),
        Binder {
            name: name_monad.clone(),
            typ: Term::app_lib("Monad", vec![Term::Name(name_monad.clone())]),
            kind: BinderKind::Instance,
        },
    ]
}

/// Translates the body of a definition to a Lean function over `call`.
///
/// Also returns the number of alternatives that fall back after a request.
fn body(
    typs: &Typs<'_>,
    reqs: &Reqs,
    view: &View<'_>,
    name: &ast::Name,
    instrs: &[&Instr],
    stats: &mut Stats,
) -> Res<(Def, usize)> {
    let mut ctx = Ctx::new(typs, reqs, stats);
    let name_monad = ctx.fresh("m");
    let name_answer = ctx.fresh("A");
    let mut binders = binders_monad(&name_monad);
    binders
        .push(Binder::explicit(ctx.name_call.clone(), typ_call(reqs, &name_monad, &name_answer)));
    // Each type parameter comes with its equality test
    for tparam in view.tparams {
        let name_tparam = ctx.fresh(&tparam.node);
        let name_beq = ctx.fresh(&format!("beq_{}", tparam.node));
        binders.push(Binder::explicit(name_tparam.clone(), Term::Sort(Sort::Type)));
        binders.push(Binder::explicit(
            name_beq,
            Term::app_lib("BEq", vec![Term::Name(name_tparam.clone())]),
        ));
        ctx.tparams.insert(table::key(tparam), name_tparam);
    }
    // A parameter that is a variable binds it; any other is matched in the body
    let mut exps_pat = Vec::new();
    for param in &view.params {
        let typ = typ_param(typs, reqs, &ctx.tparams, param)?;
        let name_param = match param {
            ParamView::Exp(_, Some(exp)) => match ctx.var_param(exp) {
                Some(name_param) => name_param,
                None => {
                    let name_param = ctx.fresh("a");
                    exps_pat.push((*exp, name_param.clone()));
                    name_param
                }
            },
            ParamView::Exp(_, None) => ctx.fresh("a"),
            ParamView::Def(id, ..) => {
                let name_param = ctx.fresh(&id.node);
                ctx.defs
                    .insert(exp::key_def(&table::key(*id)), name_param.clone());
                name_param
            }
        };
        binders.push(Binder::explicit(name_param, typ));
    }
    for (exp, name_param) in exps_pat {
        ctx.param(exp, &name_param)?;
    }
    let term_body = ctx.body(instrs.iter().copied(), view.block_else)?;
    let term_answer = typ_ret(typs, &ctx.tparams, view)?;
    let count_fallbacks = fallbacks(&term_body, &ctx.name_call);
    let def = Def {
        keyword: DefKeyword::Def,
        is_noncomputable: false,
        name: name.clone(),
        params: binders,
        typ: Term::app_lib("OptionT", vec![Term::Name(name_monad), term_answer]),
        body: term_body,
    };
    Ok((def, count_fallbacks))
}

// == Fallbacks

/// Counts the alternatives that make a request and are not tried last.
///
/// When such an alternative fails after its request, `<|>` goes on to the next
/// one, and what the request did is not undone.
fn fallbacks(term_body: &Term, name_call: &ast::Name) -> usize {
    let mut count = 0;
    term_body.visit(&mut |term| {
        let Term::OrElse(terms) = term else { return };
        for term_tried in &terms[..terms.len().saturating_sub(1)] {
            let mut has_request = false;
            term_tried.visit(&mut |term_inner| {
                has_request |= matches!(term_inner, Term::Name(name) if name == name_call);
            });
            count += usize::from(has_request);
        }
    });
    count
}

// == Handler

/// The variables of a handler: the monad, the host, `call`, the answer types, the request.
struct Vars {
    monad: ast::Name,
    host: ast::Name,
    call: ast::Name,
    answer: ast::Name,
    answer_inner: ast::Name,
    req: ast::Name,
}

impl Vars {
    fn new() -> Self {
        let var = |text: &str| ast::Name::var(Seg::new(text));
        Vars {
            monad: var("m"),
            host: var("host"),
            call: var("call"),
            answer: var("A"),
            answer_inner: var("B"),
            req: var("req"),
        }
    }
}

/// One arm of a group's handler: the request and the term that answers it.
fn arm(reqs: &Reqs, view: &View<'_>, req: &Req, has_body: bool, vars: &Vars) -> Arm {
    let count = view.tparams.len() * 2 + view.params.len();
    let terms: Vec<Term> = (0..count)
        .map(|idx| Term::Name(ast::Name::var(Seg::new(&format!("a{idx}")))))
        .collect();
    let pat = Term::app(Term::Name(req.ctor.clone()), terms.clone());
    let body = match (&req.body, has_body) {
        (Some(name_body), true) => {
            let mut terms_body = vec![Term::Name(vars.call.clone())];
            terms_body.extend(terms);
            Term::app(Term::Name(name_body.clone()), terms_body)
        }
        // The host answers what the specification leaves to it
        _ => Term::app(Term::Name(vars.host.clone()), vec![reqs.term(req, terms)]),
    };
    Arm { pats: vec![Term::Wild, pat], body }
}

/// Declares a handler over requests of the type `name_typ` with the given arms.
fn handler(
    reqs: &Reqs,
    name: &ast::Name,
    name_typ: &ast::Name,
    arms: Vec<Arm>,
    vars: &Vars,
) -> Def {
    let mut binders = binders_monad(&vars.monad);
    let typ_ask = typ_call(reqs, &vars.monad, &vars.answer_inner);
    binders.push(Binder::explicit(vars.host.clone(), typ_ask.clone()));
    binders.push(Binder::explicit(vars.call.clone(), typ_ask));
    binders.push(Binder::implicit(vars.answer.clone(), Term::Sort(Sort::Type)));
    let term_answer = Term::Name(vars.answer.clone());
    binders.push(Binder::explicit(
        vars.req.clone(),
        Term::app(Term::Name(name_typ.clone()), vec![term_answer.clone()]),
    ));
    Def {
        keyword: DefKeyword::Def,
        is_noncomputable: false,
        name: name.clone(),
        params: binders,
        typ: Term::app_lib("OptionT", vec![Term::Name(vars.monad.clone()), term_answer.clone()]),
        body: Term::Match(vec![term_answer, Term::Name(vars.req.clone())], arms),
    }
}

/// Declares the handler of all requests: each goes to the handler of its group.
fn handler_top(reqs: &Reqs, vars: &Vars) -> Def {
    let name_inner = ast::Name::var(Seg::new("r"));
    let arms = reqs
        .groups
        .iter()
        .map(|group| {
            let terms = vec![
                Term::Name(vars.host.clone()),
                Term::Name(vars.call.clone()),
                Term::Name(name_inner.clone()),
            ];
            Arm {
                pats: vec![
                    Term::Wild,
                    Term::app(Term::Name(group.ctor.clone()), vec![Term::Name(name_inner.clone())]),
                ],
                body: Term::app(Term::Name(group.name_handle.clone()), terms),
            }
        })
        .collect();
    handler(reqs, &reqs.name_handle, &reqs.name_typ, arms, vars)
}

/// Declares the request types: one per group, and `Exec.Req` over the groups.
///
/// A request that takes a function mentions `Exec.Req`, so the types are mutual.
fn signature(reqs: &Reqs, ctors: Vec<(usize, Ctor)>) -> Decl {
    let typ = Term::Arrow(Box::new(Term::Sort(Sort::Type)), Box::new(Term::Sort(Sort::Type1)));
    let inductive = |name: &ast::Name, ctors| {
        Decl::new(DeclKind::Inductive(Inductive {
            name: name.clone(),
            params: Vec::new(),
            typ: typ.clone(),
            ctors,
            derives: Vec::new(),
        }))
    };
    let mut ctors_group: Vec<Vec<Ctor>> = reqs.groups.iter().map(|_| Vec::new()).collect();
    for (group, ctor) in ctors {
        ctors_group[group].push(ctor);
    }
    let name_answer = ast::Name::var(Seg::new("A"));
    let term_answer = Term::Name(name_answer.clone());
    let mut decls = Vec::new();
    let mut ctors_top = Vec::new();
    for (group, ctors) in reqs.groups.iter().zip(ctors_group) {
        decls.push(inductive(&group.name_typ, ctors));
        let term_group = Term::app(Term::Name(group.name_typ.clone()), vec![term_answer.clone()]);
        let term_req = Term::app(Term::Name(reqs.name_typ.clone()), vec![term_answer.clone()]);
        ctors_top.push(Ctor {
            doc: None,
            name: group.ctor.clone(),
            binders: vec![Binder::implicit(name_answer.clone(), Term::Sort(Sort::Type))],
            typ: Term::Arrow(Box::new(term_group), Box::new(term_req)),
        });
    }
    decls.push(inductive(&reqs.name_typ, ctors_top));
    Decl::new(DeclKind::Mutual(decls))
}

// == Entry

/// Declares the three layers of the interaction trees as blocks.
///
/// A request whose type has no Lean form is left out,
/// and a definition whose body has none is answered by the host;
/// both are recorded as placeholders.
/// Also returns, per definition, how many alternatives fall back after a request.
pub fn generate(
    spec: &Spec,
    typs: &Typs<'_>,
    targets: &Targets,
    reqs: &mut Reqs,
    homes: &HashMap<String, Vec<String>>,
    stats: &mut Stats,
) -> (Vec<Block>, Vec<(String, usize)>) {
    let views: Vec<View<'_>> = views(spec, targets, &reqs.hosted)
        .into_iter()
        .map(|(_, view)| view)
        .collect();
    let mut records = Vec::new();
    let record = |view: &View<'_>, name: &ast::Name, form, reason: String| Record {
        name: name.clone(),
        kind: view.kind,
        source: view.source.clone(),
        form,
        reason,
        file: ModPath::default(),
    };
    // The signature: one request per definition whose types Lean has
    let mut ctors = Vec::new();
    let mut views_typed = Vec::new();
    for view in views {
        match ctor(typs, reqs, &view) {
            Ok(ctor) => {
                ctors.push((reqs.by_key[&view.key].group, ctor));
                views_typed.push(view);
            }
            Err(reason) => {
                let req = reqs.by_key.remove(&view.key).expect("a view has a request");
                records.push(record(&view, &req.ctor, "placeholder", reason));
            }
        }
    }
    let mut blocks = vec![Block {
        decls: vec![signature(reqs, ctors)],
        layer: Layer::Sig,
        home: vec![String::from("Sig")],
        is_recursive: false,
        records: Vec::new(),
    }];
    // The bodies, each alone, and the arms that tie them
    let vars = Vars::new();
    let mut arms: Vec<Vec<Arm>> = reqs.groups.iter().map(|_| Vec::new()).collect();
    let mut fallbacks_all = Vec::new();
    for view in &views_typed {
        let req = &reqs.by_key[&view.key];
        let result = match (&view.instrs, &req.body) {
            (Some(instrs), Some(name_body)) => {
                Some(body(typs, reqs, view, name_body, instrs, stats).map(|def| (def, name_body)))
            }
            _ => None,
        };
        let has_body = matches!(result, Some(Ok(_)));
        arms[req.group].push(arm(reqs, view, req, has_body, &vars));
        match result {
            Some(Ok(((def, count), name_body))) => {
                if count > 0 {
                    stats.count("tree: definitions that fall back after a request");
                    fallbacks_all.push((view.source.clone(), count));
                }
                blocks.push(Block {
                    decls: vec![Decl::new(DeclKind::Def(def))],
                    layer: Layer::Body,
                    home: homes.get(&view.source).cloned().unwrap_or_default(),
                    is_recursive: false,
                    records: vec![record(view, name_body, "def", String::new())],
                });
            }
            Some(Err(reason)) => {
                stats.count("tree: body left to the host");
                records.push(record(view, &req.ctor, "placeholder", reason));
            }
            None => records.push(record(view, &req.ctor, "request", String::new())),
        }
    }
    blocks[0].records = records;
    // The tie: a handler per group, then the handler of all requests
    let mut decls_tie: Vec<Decl> = reqs
        .groups
        .iter()
        .zip(arms)
        .map(|(group, arms)| {
            let def = handler(reqs, &group.name_handle, &group.name_typ, arms, &vars);
            Decl::new(DeclKind::Def(def))
        })
        .collect();
    decls_tie.push(Decl::new(DeclKind::Def(handler_top(reqs, &vars))));
    blocks.push(Block {
        decls: decls_tie,
        layer: Layer::Tie,
        home: vec![String::from("Tie")],
        is_recursive: false,
        records: Vec::new(),
    });
    (blocks, fallbacks_all)
}
