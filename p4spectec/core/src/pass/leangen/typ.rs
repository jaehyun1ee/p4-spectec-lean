//! Lean types for specification types
//!
//! `bool`, `nat`, `int`, and `text` become `Bool`, `Nat`, `Int`, and `String`;
//! `t*` and `t?` become `List` and `Option`, a tuple becomes a product,
//! and a function parameter becomes a relation over its inputs and result.
//! `Typs::term` translates a type, `Typs::expand` unfolds aliases
//! so the translators can find the variant or struct a type names.

use std::collections::{HashMap, HashSet};

use crate::lang::{al::ast::*, common::prim::num, data::typ::FuncTyp};

use super::{
    ast::{self, Op, Sort, Term},
    name, support,
    table::{self, Table, TypInfo, TypShape},
};

/// The outcome of translating: a result, or the construct that has no Lean form.
pub type Res<T> = Result<T, String>;

/// The Lean names of the type parameters in scope, by their printed names.
pub type TParams = HashMap<String, ast::Name>;

/// Replaces type parameters by types.
pub fn subst(typ: &Typ, typs_tparam: &HashMap<String, Typ>) -> Typ {
    let kind = match &typ.node {
        TypKind::Var(name, targs) => {
            // A parameter stands alone; a constructor keeps its name
            if let (true, Some(typ_arg)) = (targs.is_empty(), typs_tparam.get(&table::key(name))) {
                return typ_arg.clone();
            }
            let targs = targs.iter().map(|targ| subst(targ, typs_tparam)).collect();
            TypKind::Var(name.clone(), targs)
        }
        TypKind::Tuple(typs) => {
            TypKind::Tuple(typs.iter().map(|typ| subst(typ, typs_tparam)).collect())
        }
        TypKind::Iter(typ_inner, iter) => {
            TypKind::Iter(Box::new(subst(typ_inner, typs_tparam)), *iter)
        }
        TypKind::Func(func_typ) => TypKind::Func(FuncTyp {
            tparams: func_typ.tparams.clone(),
            typs_params: func_typ
                .typs_params
                .iter()
                .map(|typ| subst(typ, typs_tparam))
                .collect(),
            typ_ret: Box::new(subst(&func_typ.typ_ret, typs_tparam)),
        }),
        TypKind::Bool | TypKind::Num(_) | TypKind::Text => typ.node.clone(),
    };
    crate::phrase!(node: kind, span: typ.span)
}

/// Wraps a type in iterations, innermost first.
pub fn iterate(typ: &Typ, iters: &[Iter]) -> Typ {
    crate::lang::data::typ::make::iterate(typ.clone(), iters)
}

/// The type translator of one specification.
pub struct Typs<'a> {
    pub table: &'a Table,
}

impl<'a> Typs<'a> {
    /// The definition a type names, with its arguments.
    fn named<'b>(&self, typ: &'b TypKind) -> Option<(&'a TypInfo, &'b [Typ])> {
        let TypKind::Var(name, targs) = typ else { return None };
        self.table
            .typs
            .get(&table::key(name))
            .map(|info| (info, targs.as_slice()))
    }

    /// Unfolds one alias at the head of a type, if there is one.
    fn unfold(&self, typ: &TypKind) -> Option<Typ> {
        let (info, targs) = self.named(typ)?;
        let TypShape::Alias(typ_body) = &info.shape else { return None };
        let typs_tparam = info
            .tparams
            .iter()
            .cloned()
            .zip(targs.iter().cloned())
            .collect();
        Some(subst(typ_body, &typs_tparam))
    }

    /// Unfolds the aliases at the head of a type.
    pub fn expand(&self, typ: &TypKind) -> TypKind {
        let mut typ = typ.clone();
        while let Some(typ_body) = self.unfold(&typ) {
            typ = typ_body.node;
        }
        typ
    }

    /// The variant or struct a type names, after unfolding aliases.
    pub fn info(&self, typ: &TypKind) -> Res<&'a TypInfo> {
        let typ = self.expand(typ);
        self.named(&typ)
            .map(|(info, _)| info)
            .ok_or_else(|| "a case or field of an unnamed type".to_string())
    }

    /// The constructor of a case of the variant an expression's type names.
    pub fn ctor(&self, typ: &TypKind, mixop: &Mixop) -> Res<(ast::Name, usize)> {
        let info = self.info(typ)?;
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
    pub fn fields(&self, typ: &TypKind) -> Res<(ast::Name, Vec<(String, ast::Name)>)> {
        let info = self.info(typ)?;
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
    pub fn field(&self, typ: &TypKind, atom: &Atom) -> Res<ast::Name> {
        let key = table::key(atom);
        let (_, fields) = self.fields(typ)?;
        fields
            .into_iter()
            .find_map(|(key_field, name)| (key_field == key).then_some(name))
            .ok_or_else(|| format!("an unknown field {key}"))
    }

    /// Whether an expression of this type is a text, which Lean does not index as a list.
    pub fn is_text(&self, typ: &TypKind) -> bool {
        matches!(self.expand(typ), TypKind::Text)
    }

    /// Whether Lean finds an `Inhabited` instance for the type on its own.
    pub fn is_inhabited(&self, typ: &TypKind) -> bool {
        match self.expand(typ) {
            TypKind::Bool | TypKind::Num(_) | TypKind::Text | TypKind::Iter(..) => true,
            TypKind::Tuple(typs) => typs.iter().all(|typ| self.is_inhabited(&typ.node)),
            TypKind::Var(..) | TypKind::Func(_) => false,
        }
    }

    /// Translates a type.
    ///
    /// `tparams` maps the type parameters in scope to their Lean names;
    /// the aliases in `inline` are unfolded, for use inside their own block.
    pub fn term(&self, tparams: &TParams, inline: &HashSet<String>, typ: &TypKind) -> Res<Term> {
        match typ {
            TypKind::Bool => Ok(Term::lib("Bool")),
            TypKind::Num(num::Typ::Nat) => Ok(Term::lib("Nat")),
            TypKind::Num(num::Typ::Int) => Ok(Term::lib("Int")),
            TypKind::Text => Ok(Term::lib("String")),
            TypKind::Var(name, targs) => {
                let key = table::key(name);
                // A parameter in scope shadows nothing: globals are qualified
                if let (true, Some(name_tparam)) = (targs.is_empty(), tparams.get(&key)) {
                    return Ok(Term::Name(name_tparam.clone()));
                }
                if inline.contains(&key) {
                    let typ_body = self.unfold(typ).expect("an inlined type is an alias");
                    return self.term(tparams, inline, &typ_body.node);
                }
                let info = self
                    .table
                    .typs
                    .get(&key)
                    .ok_or_else(|| format!("unknown type {key}"))?;
                let terms = targs
                    .iter()
                    .map(|targ| self.term(tparams, inline, &targ.node))
                    .collect::<Res<Vec<_>>>()?;
                Ok(Term::app(Term::Name(info.name.clone()), terms))
            }
            TypKind::Tuple(typs) => match typs.as_slice() {
                [] => Ok(Term::lib("Unit")),
                typs => {
                    let mut terms = typs
                        .iter()
                        .map(|typ| self.term(tparams, inline, &typ.node))
                        .collect::<Res<Vec<_>>>()?;
                    // A product associates to the right
                    let term_last = terms.pop().expect("a tuple type has a component");
                    Ok(terms
                        .into_iter()
                        .rev()
                        .fold(term_last, |term_r, term_l| Term::infix(Op::Prod, term_l, term_r)))
                }
            },
            TypKind::Iter(typ_inner, iter) => {
                let term = self.term(tparams, inline, &typ_inner.node)?;
                Ok(match iter {
                    Iter::List => Term::app_lib("List", vec![term]),
                    Iter::Opt => Term::app_lib("Option", vec![term]),
                })
            }
            TypKind::Func(func_typ) => {
                if !func_typ.tparams.is_empty() {
                    return Err("a function parameter with type parameters".to_string());
                }
                let mut terms = func_typ
                    .typs_params
                    .iter()
                    .map(|typ| self.term(tparams, inline, &typ.node))
                    .collect::<Res<Vec<_>>>()?;
                let term_ret = self.term(tparams, inline, &func_typ.typ_ret.node)?;
                terms.push(term_ret);
                Ok(Term::arrows(terms, Term::Sort(Sort::Prop)))
            }
        }
    }
}
