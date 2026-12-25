//! Constructors for generated AL syntax with default spans
//!
//! The passes build expressions, premises, clauses, and definitions
//! that have no source text; every helper here annotates the node
//! with the type the interpreter needs and the default span.

use std::collections::HashSet;
use std::rc::Rc;

use crate::lang::{
    al::ast::*,
    common::{notation::atom, prim::bool as prim_bool, source::Span},
    data::{notation::tree, typ},
    hints::input::InputHint,
};

use crate::{note_phrase, phrase};

use super::walk;

/// Names the module that holds the generated definitions.
pub const MODULE: &str = "LeanPrep";

// == Identifiers

/// An identifier with the default span.
pub fn id(text: &str) -> Id {
    phrase!(node: text.into(), span: Span::default())
}

// == Fresh names

/// A supply of variable names that no rule or clause of a specification uses.
pub struct Fresh {
    ids: HashSet<String>,
}

impl Fresh {
    /// Collects every variable name a specification mentions.
    pub fn new(spec: &mut Spec) -> Self {
        let mut ids = HashSet::new();
        walk::spec_units(spec, &mut |mut unit| {
            walk::unit_exps(&mut unit, &mut |exp| {
                walk::visit_exp(exp, &mut |exp| {
                    if let ExpKind::Name(name) = &exp.node {
                        ids.insert(name.id().node.to_string());
                    }
                });
            });
        });
        Fresh { ids }
    }

    /// An unused name `base_N`, reserved from now on.
    pub fn id(&mut self, base: &str) -> Id {
        let mut idx = 0;
        loop {
            let text = format!("{base}_{idx}");
            if self.ids.insert(text.clone()) {
                return id(&text);
            }
            idx += 1;
        }
    }
}

// == Definition names

/// The names of the relations and functions, so generated ones clash with none.
pub struct Names {
    texts: HashSet<String>,
}

impl Names {
    /// Collects the names of the relations and functions of a specification.
    pub fn new(spec: &Spec) -> Self {
        let texts = spec
            .iter()
            .flat_map(|module| &module.defs)
            .filter_map(|def| match &def.node {
                DefKind::Rel(RelDef::Defined(rel)) => Some(rel.qid.id.node.to_string()),
                DefKind::Rel(RelDef::Extern(rel)) => Some(rel.qid.id.node.to_string()),
                DefKind::MetaFunc(MetaFuncDef::Defined(func)) => Some(func.qid.id.node.to_string()),
                DefKind::MetaFunc(MetaFuncDef::Table(func)) => Some(func.qid.id.node.to_string()),
                DefKind::MetaFunc(MetaFuncDef::Builtin(func)) => Some(func.qid.id.node.to_string()),
                DefKind::MetaFunc(MetaFuncDef::Extern(func)) => Some(func.qid.id.node.to_string()),
                DefKind::Typ(_) | DefKind::Var(_) => None,
            })
            .collect();
        Names { texts }
    }

    /// A generated definition named `text`, or `text_N` when that is taken.
    pub fn qid(&mut self, text: &str) -> QId {
        let mut text_unique = text.to_string();
        let mut idx = 0;
        while !self.texts.insert(text_unique.clone()) {
            idx += 1;
            text_unique = format!("{text}_{idx}");
        }
        QId::new(id(MODULE), id(&text_unique))
    }
}

// == Expressions

/// The type of an expression as a spanned type.
pub fn typ_of(exp: &Exp) -> Typ {
    phrase!(node: exp.note.as_ref().clone(), span: exp.span)
}

/// An expression of the given form and type.
pub fn exp(kind: ExpKind, typ: &Typ) -> Exp {
    note_phrase!(node: kind, note: typ.node.clone(), span: Span::default())
}

/// A variable reference.
pub fn name(name: &Name, typ: &Typ) -> Exp {
    exp(ExpKind::Name(name.clone()), typ)
}

/// A boolean literal.
pub fn bool(value: bool) -> Exp {
    exp(ExpKind::Bool(value), &typ::make::bool())
}

/// The negation of a boolean expression.
pub fn not(exp_inner: Exp) -> Exp {
    let kind = ExpKind::Un(UnOp::Bool(prim_bool::UnOp::Not), OpTyp::Bool, Box::new(exp_inner));
    exp(kind, &typ::make::bool())
}

/// A conjunction of two boolean expressions.
pub fn and(exp_l: Exp, exp_r: Exp) -> Exp {
    let kind = ExpKind::Bin(
        BinOp::Bool(prim_bool::BinOp::And),
        OpTyp::Bool,
        Box::new(exp_l),
        Box::new(exp_r),
    );
    exp(kind, &typ::make::bool())
}

/// A case of `typ` with the given shape and arguments.
pub fn case(mixop: &Rc<tree::Mixop>, args: Vec<Exp>, typ: &Typ) -> Exp {
    let not_exp = tree::Mixfix::new(mixop.clone(), args).expect("case arguments fit the mixop");
    exp(ExpKind::Case(Box::new(not_exp)), typ)
}

/// A test of an expression against a shape.
pub fn matches(exp_tested: Exp, pattern: Pattern) -> Exp {
    exp(ExpKind::Match(Box::new(exp_tested), pattern), &typ::make::bool())
}

/// A list of a head and a tail.
pub fn cons(exp_head: Exp, exp_tail: Exp, typ: &Typ) -> Exp {
    exp(ExpKind::Cons(Box::new(exp_head), Box::new(exp_tail)), typ)
}

/// A call of a global function on value arguments.
pub fn call(qid: &QId, targs: Vec<Targ>, args: Vec<Exp>, typ: &Typ) -> Exp {
    let args = args
        .into_iter()
        .map(|arg| phrase!(node: ArgKind::Exp(Box::new(arg)), span: Span::default()))
        .collect();
    exp(ExpKind::Call(Name::Qualified(qid.clone()), targs, args), typ)
}

// == Premises

/// `if exp`.
pub fn prem_if(exp: Exp) -> Prem {
    phrase!(node: PremKind::If(IfPrem { exp }), span: Span::default())
}

/// `let exp_l = exp_r`.
pub fn prem_let(exp_l: Exp, exp_r: Exp) -> Prem {
    phrase!(node: PremKind::Let(LetPrem { exp_l, exp_r }), span: Span::default())
}

// == Relations

/// A generated relation's name and notation: a tag followed by every argument.
pub struct Notation {
    pub qid: QId,
    mixop: Rc<tree::Mixop>,
    input_hint: InputHint,
}

impl Notation {
    /// The notation of a relation whose first `count_input` of `count` arguments are inputs.
    pub fn new(qid: QId, count_input: usize, count: usize) -> Self {
        let atom =
            phrase!(node: atom::Atom::Tag(qid.id.node.to_uppercase()), span: Span::default());
        let mut mixops = vec![tree::Mixop::Atom(atom)];
        mixops.extend((0..count).map(|_| tree::Mixop::Arg));
        let input_hint = InputHint::new(
            (0..count_input)
                .map(|idx| phrase!(node: idx, span: Span::default()))
                .collect(),
        );
        Notation { qid, mixop: Rc::new(tree::Mixop::Seq(mixops)), input_hint }
    }

    /// A premise that invokes the relation.
    ///
    /// A relation without outputs is only asked whether it holds.
    pub fn invoke(&self, exps_input: Vec<Exp>, exps_output: Vec<Exp>) -> Prem {
        let has_output = !exps_output.is_empty();
        let exps = exps_input.into_iter().chain(exps_output).collect();
        let not_exp =
            tree::Mixfix::new(self.mixop.clone(), exps).expect("arguments fit the notation");
        let prem_kind = if has_output {
            let input_hint = self.input_hint.clone();
            PremKind::Rule(RulePrem { qid: self.qid.clone(), not_exp, input_hint })
        } else {
            PremKind::IfHold(IfHoldPrem { qid: self.qid.clone(), not_exp })
        };
        phrase!(node: prem_kind, span: Span::default())
    }

    /// A rule group with one path.
    pub fn group(
        text: &str,
        exps_input: Vec<Exp>,
        prems_match: Vec<Prem>,
        prems: Vec<Prem>,
        res: Vec<Exp>,
    ) -> RuleGroup {
        let rule_match =
            RuleMatch { exps_signature: exps_input.clone(), exps_input, prems: prems_match };
        let rule_path = RulePath { id: id(text), prems, res };
        let group = RuleGroupKind {
            id: id(text),
            vars_local: Vec::new(),
            rule_match,
            rule_paths: vec![rule_path],
        };
        phrase!(node: group, span: Span::default())
    }

    /// The relation's definition over its argument types.
    pub fn rel(&self, typs: Vec<Typ>, rule_groups: Vec<RuleGroup>) -> Def {
        let not_typ = tree::Mixfix::new(self.mixop.clone(), typs).expect("types fit the notation");
        let rel = DefinedRel {
            qid: self.qid.clone(),
            not_typ: phrase!(node: not_typ, span: Span::default()),
            input_hint: self.input_hint.clone(),
            rule_groups,
            else_group: None,
            hints: Vec::new(),
        };
        phrase!(node: DefKind::Rel(RelDef::Defined(Box::new(rel))), span: Span::default())
    }
}

// == Definitions

/// A clause over value arguments.
pub fn clause(args: Vec<Exp>, prems: Vec<Prem>, ret: Exp) -> Clause {
    let args = args
        .into_iter()
        .map(|arg| phrase!(node: ArgKind::Exp(Box::new(arg)), span: Span::default()))
        .collect();
    phrase!(node: ClauseKind { args, vars_local: Vec::new(), ret, prems }, span: Span::default())
}

/// A function over type and value parameters, defined by clauses alone.
pub fn func(
    qid: &QId,
    tparams: Vec<TParam>,
    typs_param: &[Typ],
    typ_ret: &Typ,
    clauses: Vec<Clause>,
) -> Def {
    let params = typs_param
        .iter()
        .map(|typ| phrase!(node: ParamKind::Exp(typ.clone()), span: Span::default()))
        .collect();
    let func = DefinedFunc {
        qid: qid.clone(),
        tparams,
        params,
        typ: typ_ret.clone(),
        clauses,
        else_clause: None,
        hints: Vec::new(),
    };
    phrase!(node: DefKind::MetaFunc(MetaFuncDef::Defined(Box::new(func))), span: Span::default())
}

/// Adds generated definitions to the module that holds them, creating it at the end.
pub fn append(spec: &mut Spec, defs: Vec<Def>) {
    if defs.is_empty() {
        return;
    }
    match spec
        .iter_mut()
        .find(|module| module.modid.node.as_ref() == MODULE)
    {
        Some(module) => module.defs.extend(defs),
        None => spec.push(Module { modid: id(MODULE), defs }),
    }
}
