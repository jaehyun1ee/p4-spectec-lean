//! Lean names and shapes of every definition of a specification
//!
//! `Table::new` walks the specification once and gives each type, relation,
//! and function its Lean name, and each case and field its member name.
//! The translators look definitions up by the printed specification name,
//! `Mod#id`; relations and functions have separate name spaces there
//! and share one in Lean.
//! A name starts without a file: `layout` decides the files afterwards.

use std::collections::HashMap;

use crate::lang::{al::ast::*, traits::print::Print};

use super::{
    ast::{self, NameKind, Seg},
    name::{self, Names},
    print,
};

// == Entries

/// One case of a variant type.
pub struct CaseInfo {
    /// The shape of its mixop, as `name::key_mixop` prints it.
    pub key: String,
    pub ctor: ast::Name,
    pub typs: Vec<Typ>,
}

/// One field of a struct type.
pub struct FieldInfo {
    /// The atom as the specification prints it.
    pub key: String,
    pub field: ast::Name,
    pub typ: Typ,
}

/// The body of a type definition.
pub enum TypShape {
    Variant(Vec<CaseInfo>),
    Struct(Vec<FieldInfo>),
    Alias(Typ),
    Extern,
}

/// A type definition.
pub struct TypInfo {
    pub name: ast::Name,
    pub tparams: Vec<String>,
    pub shape: TypShape,
}

/// How a relation or function is declared in Lean.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CallKind {
    /// A definition with rules: an inductive proposition, a tree, or both.
    Defined,
    /// A Lean function: a builtin or extern function.
    Host,
    /// A host relation: an extern relation.
    HostRel,
}

/// A relation or function.
pub struct CallInfo {
    /// The name of the inductive proposition or the host function.
    pub name: ast::Name,
    pub kind: CallKind,
    /// The number of value and function parameters.
    pub arity: usize,
}

/// The Lean view of a specification's definitions.
pub struct Table {
    pub typs: HashMap<String, TypInfo>,
    pub rels: HashMap<String, CallInfo>,
    pub funcs: HashMap<String, CallInfo>,
    /// Spellings no local variable may take: module and library roots.
    pub roots: Vec<String>,
    /// The spellings of the global names, to keep generated ones apart.
    pub names: Names,
}

// == Construction

/// The printed specification name of a definition.
pub fn key<T: Print + ?Sized>(syntax: &T) -> String {
    Print::to_string(syntax)
}

/// Describes the cases, fields, or alias of a defined type.
fn shape(name_typ: &ast::Name, def_typ: &DefTyp) -> TypShape {
    match &def_typ.node {
        DefTypKind::Plain(typ) => TypShape::Alias(typ.clone()),
        DefTypKind::Struct(typ_fields) => {
            let mut names = Names::default();
            let fields = typ_fields
                .iter()
                .map(|typ_field| {
                    let key = key(&typ_field.atom);
                    let seg = names.unique(NameKind::Field, &key);
                    FieldInfo {
                        key,
                        field: name_typ.member(NameKind::Field, seg),
                        typ: typ_field.typ.clone(),
                    }
                })
                .collect();
            TypShape::Struct(fields)
        }
        DefTypKind::Variant(typ_cases) => {
            let mut names = Names::default();
            let cases = typ_cases
                .iter()
                .map(|typ_case| {
                    let mixop = typ_case.not_typ.node.mixop();
                    let seg = names.unique(NameKind::Ctor, &name::ctor(mixop));
                    CaseInfo {
                        key: name::key_mixop(mixop),
                        ctor: name_typ.member(NameKind::Ctor, seg),
                        typs: typ_case.not_typ.node.args().to_vec(),
                    }
                })
                .collect();
            TypShape::Variant(cases)
        }
    }
}

impl Table {
    /// Takes a global name `Mod.id` of the given kind.
    pub fn global(&mut self, kind: NameKind, text_module: &str, text: &str) -> ast::Name {
        // Disambiguate against the spellings under the same module
        let prefix = format!("{}.", print::root(text_module));
        let seg = self.names.unique_in(&prefix, kind, text);
        ast::Name { module: ast::ModPath::default(), kind, path: vec![Seg::new(text_module), seg] }
    }

    /// Names every definition of a specification.
    pub fn new(spec: &Spec) -> Self {
        let mut table = Table {
            typs: HashMap::new(),
            rels: HashMap::new(),
            funcs: HashMap::new(),
            roots: print::ROOTS
                .iter()
                .map(|root| String::from(*root))
                .collect(),
            names: Names::default(),
        };
        // Name the types first, so a function that shares a name takes the suffix
        for module_spec in spec {
            table.roots.push(print::root(&module_spec.modid.node));
            for def in &module_spec.defs {
                let DefKind::Typ(typ_def) = &def.node else { continue };
                let qid = match typ_def {
                    TypDef::Extern(typ) => &typ.qid,
                    TypDef::Defined(typ) => &typ.qid,
                };
                let name = table.global(NameKind::Typ, &qid.module.node, &qid.id.node);
                let (tparams, shape) = match typ_def {
                    TypDef::Extern(_) => (Vec::new(), TypShape::Extern),
                    TypDef::Defined(typ) => {
                        (typ.tparams.iter().map(key).collect(), shape(&name, &typ.def_typ))
                    }
                };
                table
                    .typs
                    .insert(key(qid), TypInfo { name, tparams, shape });
            }
        }
        for def in spec.iter().flat_map(|module_spec| &module_spec.defs) {
            match &def.node {
                DefKind::Typ(_) | DefKind::Var(_) => {}
                DefKind::Rel(rel_def) => {
                    let (qid, kind, arity) = match rel_def {
                        RelDef::Extern(rel) => {
                            (&rel.qid, CallKind::HostRel, rel.not_typ.node.arity())
                        }
                        RelDef::Defined(rel) => {
                            (&rel.qid, CallKind::Defined, rel.not_typ.node.arity())
                        }
                    };
                    let name = table.global(NameKind::Rel, &qid.module.node, &qid.id.node);
                    table.rels.insert(key(qid), CallInfo { name, kind, arity });
                }
                DefKind::MetaFunc(func_def) => {
                    let (qid, kind, arity) = match func_def {
                        MetaFuncDef::Extern(func) => (&func.qid, CallKind::Host, func.params.len()),
                        MetaFuncDef::Builtin(func) => {
                            (&func.qid, CallKind::Host, func.params.len())
                        }
                        MetaFuncDef::Table(func) => {
                            (&func.qid, CallKind::Defined, func.params.len())
                        }
                        MetaFuncDef::Defined(func) => {
                            (&func.qid, CallKind::Defined, func.params.len())
                        }
                    };
                    let kind_name =
                        if kind == CallKind::Host { NameKind::Func } else { NameKind::Rel };
                    let name = table.global(kind_name, &qid.module.node, &qid.id.node);
                    table.funcs.insert(key(qid), CallInfo { name, kind, arity });
                }
            }
        }
        table
    }
}
