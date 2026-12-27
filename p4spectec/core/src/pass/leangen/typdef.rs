//! Lean declarations for the types of a specification
//!
//! A variant is an `inductive` with one constructor per case,
//! a struct is a `structure`, an alias is an `abbrev`,
//! and an extern type is an `opaque` type.
//! Types that refer to each other share one `mutual` block (`order::sccs`),
//! inside which Lean accepts inductive types alone:
//!
//! ```text
//! syntax s = { F t }   (recursive)    inductive s | mk_ : t → s
//!                                     def s.F : s → t
//! syntax m<K> = set<pair<K>>          unfolded where the block uses it
//! ```
//!
//! `blocks` returns the type declarations in dependency order.

use std::collections::{HashMap, HashSet};

use crate::lang::al::ast::*;

use super::{
    Block, Layer, Record,
    ast::{
        self, Arm, Binder, Constant, Ctor, Decl, DeclKind, Def, DefKeyword, Inductive, NameKind,
        Seg, Sort, Structure, Term,
    },
    name::Names,
    order, support,
    table::{self, TypInfo, TypShape},
    typ::{Res, TParams, Typs},
};

/// The Lean names of a type's parameters, and their binders.
fn tparams(typs: &Typs<'_>, info: &TypInfo) -> (TParams, Vec<Binder>) {
    let mut names = Names::new(typs.table.roots.iter().cloned());
    let mut names_tparam = TParams::new();
    let mut binders = Vec::new();
    for tparam in &info.tparams {
        let name = ast::Name::var(names.unique(NameKind::Var, tparam));
        binders.push(Binder::explicit(name.clone(), Term::Sort(Sort::Type)));
        names_tparam.insert(tparam.clone(), name);
    }
    (names_tparam, binders)
}

/// The type applied to its own parameters.
fn typ_self(info: &TypInfo, binders: &[Binder]) -> Term {
    let terms = binders
        .iter()
        .map(|binder| Term::Name(binder.name.clone()))
        .collect();
    Term::app(Term::Name(info.name.clone()), terms)
}

/// Declares an alias as an abbreviation.
fn alias(typs: &Typs<'_>, info: &TypInfo, inline: &HashSet<String>) -> Res<Decl> {
    let TypShape::Alias(typ) = &info.shape else {
        return Err("a type that is no alias as an abbreviation".to_string());
    };
    let (names_tparam, binders) = tparams(typs, info);
    Ok(Decl::new(DeclKind::Def(Def {
        keyword: DefKeyword::Abbrev,
        is_noncomputable: false,
        name: info.name.clone(),
        params: binders,
        typ: Term::Sort(Sort::Type),
        body: typs.term(&names_tparam, inline, &typ.node)?,
    })))
}

/// Declares a variant or struct as an inductive type, with `inline` aliases unfolded.
///
/// A struct inside a recursion cannot be a `structure`,
/// so it becomes an inductive with a single constructor.
fn inductive(
    typs: &Typs<'_>,
    info: &TypInfo,
    inline: &HashSet<String>,
    derives: &[ast::Name],
) -> Res<Decl> {
    let (names_tparam, binders) = tparams(typs, info);
    let term_self = typ_self(info, &binders);
    let ctor = |name: ast::Name, typs_arg: &mut dyn Iterator<Item = &Typ>| -> Res<Ctor> {
        let terms = typs_arg
            .map(|typ| typs.term(&names_tparam, inline, &typ.node))
            .collect::<Res<Vec<_>>>()?;
        Ok(Ctor {
            doc: None,
            name,
            binders: Vec::new(),
            typ: Term::arrows(terms, term_self.clone()),
        })
    };
    let ctors = match &info.shape {
        TypShape::Variant(cases) => cases
            .iter()
            .map(|case| ctor(case.ctor.clone(), &mut case.typs.iter()))
            .collect::<Res<Vec<_>>>()?,
        TypShape::Struct(fields) => {
            let name = support::ctor_struct(&info.name);
            vec![ctor(name, &mut fields.iter().map(|field| &field.typ))?]
        }
        TypShape::Alias(_) | TypShape::Extern => {
            return Err("an alias or extern type as an inductive".to_string());
        }
    };
    Ok(Decl::new(DeclKind::Inductive(Inductive {
        name: info.name.clone(),
        params: binders,
        typ: Term::Sort(Sort::Type),
        ctors,
        derives: derives.to_vec(),
    })))
}

/// Declares the projections of a struct that was declared as an inductive.
fn projections(typs: &Typs<'_>, info: &TypInfo, inline: &HashSet<String>) -> Res<Vec<Decl>> {
    let TypShape::Struct(fields) = &info.shape else { return Ok(Vec::new()) };
    let (names_tparam, binders) = tparams(typs, info);
    let term_self = typ_self(info, &binders);
    let params: Vec<Binder> = binders
        .iter()
        .map(|binder| Binder::implicit(binder.name.clone(), binder.typ.clone()))
        .collect();
    let name_value = ast::Name::var(Seg::new("x"));
    let mut decls = Vec::new();
    for (idx, field) in fields.iter().enumerate() {
        let typ_field = typs.term(&names_tparam, inline, &field.typ.node)?;
        // Match the constructor and return the field at this position
        let pats = (0..fields.len())
            .map(
                |idx_field| {
                    if idx_field == idx { Term::Name(name_value.clone()) } else { Term::Wild }
                },
            )
            .collect();
        let pat = Term::app(Term::Name(support::ctor_struct(&info.name)), pats);
        let name_arg = ast::Name::var(Seg::new("s"));
        let body = Term::Match(
            vec![Term::Name(name_arg.clone())],
            vec![Arm { pats: vec![pat], body: Term::Name(name_value.clone()) }],
        );
        let mut params_def = params.clone();
        params_def.push(Binder::explicit(name_arg, term_self.clone()));
        decls.push(Decl::new(DeclKind::Def(Def {
            keyword: DefKeyword::Def,
            is_noncomputable: false,
            name: field.field.clone(),
            params: params_def,
            typ: typ_field,
            body,
        })));
    }
    Ok(decls)
}

/// Declares a type Lean knows nothing about, with an equality test when asked.
///
/// The test is as unknown as the type: `opaque T.beq : T → T → Bool`.
fn opaque(name: &ast::Name, is_compared: bool) -> Vec<Decl> {
    let typ = Term::Name(name.clone());
    let mut decls = vec![Decl::new(DeclKind::Opaque(Constant {
        name: name.clone(),
        typ: Term::Sort(Sort::Type),
    }))];
    if is_compared {
        let name_beq = name.member(NameKind::Func, Seg::new("beq"));
        decls.push(Decl::new(DeclKind::Opaque(Constant {
            name: name_beq.clone(),
            typ: Term::arrows(vec![typ.clone(), typ.clone()], Term::lib("Bool")),
        })));
        decls.push(Decl::new(DeclKind::Def(Def {
            keyword: DefKeyword::Instance,
            is_noncomputable: false,
            name: name.member(NameKind::Func, Seg::new("instBEq")),
            params: Vec::new(),
            typ: Term::app_lib("BEq", vec![typ]),
            body: Term::app_lib("BEq.mk", vec![Term::Name(name_beq)]),
        })));
    }
    decls
}

/// Declares a type outside any recursion.
fn single(typs: &Typs<'_>, info: &TypInfo, derives: &[ast::Name]) -> Res<Vec<Decl>> {
    let inline = HashSet::new();
    let decl = match &info.shape {
        TypShape::Extern => return Ok(opaque(&info.name, !derives.is_empty())),
        TypShape::Alias(_) => alias(typs, info, &inline),
        TypShape::Struct(fields) => {
            let (names_tparam, binders) = tparams(typs, info);
            let fields = fields
                .iter()
                .map(|field| {
                    Ok((field.field.clone(), typs.term(&names_tparam, &inline, &field.typ.node)?))
                })
                .collect::<Res<Vec<_>>>()?;
            Ok(Decl::new(DeclKind::Structure(Structure {
                name: info.name.clone(),
                ctor: support::ctor_struct(&info.name),
                params: binders,
                fields,
                derives: derives.to_vec(),
            })))
        }
        TypShape::Variant(_) => inductive(typs, info, &inline, derives),
    };
    Ok(vec![decl?])
}

/// Declares types that refer to each other: one `mutual` block of inductives,
/// then the projections of its structs and its aliases.
fn recursive(typs: &Typs<'_>, infos: &[&TypInfo], derives: &[ast::Name]) -> Res<Vec<Decl>> {
    // Lean looks for nested occurrences under inductive types only, never under an alias
    let inline: HashSet<String> = typs
        .table
        .typs
        .iter()
        .filter(|(_, info)| matches!(info.shape, TypShape::Alias(_)))
        .map(|(key, _)| key.clone())
        .collect();
    let mut decls_mutual = Vec::new();
    let mut decls_after = Vec::new();
    for info in infos {
        match &info.shape {
            TypShape::Variant(_) => decls_mutual.push(inductive(typs, info, &inline, derives)?),
            TypShape::Struct(_) => {
                decls_mutual.push(inductive(typs, info, &inline, derives)?);
                decls_after.extend(projections(typs, info, &inline)?);
            }
            TypShape::Alias(_) => decls_after.push(alias(typs, info, &inline)?),
            TypShape::Extern => return Err("an extern type in a recursion".to_string()),
        }
    }
    let decl = match decls_mutual.len() {
        1 => decls_mutual.pop().expect("one declaration"),
        _ => Decl::new(DeclKind::Mutual(decls_mutual)),
    };
    let mut decls = vec![decl];
    decls.extend(decls_after);
    Ok(decls)
}

/// Declares the types of a specification, each block after those it refers to.
pub fn blocks(spec: &Spec, typs: &Typs<'_>, derives: &[ast::Name]) -> Vec<Block> {
    let table = typs.table;
    let keys: Vec<(String, String)> = spec
        .iter()
        .flat_map(|module| module.defs.iter().map(move |def| (module, def)))
        .filter_map(|(module, def)| {
            match &def.node {
                DefKind::Typ(TypDef::Extern(typ)) => Some(table::key(&typ.qid)),
                DefKind::Typ(TypDef::Defined(typ)) => Some(table::key(&typ.qid)),
                _ => None,
            }
            .map(|key| (key, module.modid.node.to_string()))
        })
        .collect();
    let indices: HashMap<&str, usize> = keys
        .iter()
        .enumerate()
        .map(|(idx, (key, _))| (key.as_str(), idx))
        .collect();
    // A type refers to the types its cases, fields, or alias mention
    let edges: Vec<Vec<usize>> = keys
        .iter()
        .map(|(key, _)| {
            let mut refs = Vec::new();
            match &table.typs[key].shape {
                TypShape::Variant(cases) => cases
                    .iter()
                    .flat_map(|case| &case.typs)
                    .for_each(|typ| order::typ_refs(&typ.node, &mut refs)),
                TypShape::Struct(fields) => fields
                    .iter()
                    .for_each(|field| order::typ_refs(&field.typ.node, &mut refs)),
                TypShape::Alias(typ) => order::typ_refs(&typ.node, &mut refs),
                TypShape::Extern => {}
            }
            refs.iter()
                .filter_map(|key_ref| indices.get(key_ref.as_str()).copied())
                .collect()
        })
        .collect();
    let mut blocks = Vec::new();
    for component in order::sccs(&edges) {
        let is_recursive = component.len() > 1 || edges[component[0]].contains(&component[0]);
        let infos: Vec<&TypInfo> = component
            .iter()
            .map(|idx| &table.typs[&keys[*idx].0])
            .collect();
        let form = |info: &TypInfo| match (&info.shape, is_recursive) {
            (TypShape::Extern, _) => "opaque",
            (TypShape::Alias(_), _) => "abbrev",
            (TypShape::Struct(_), false) => "structure",
            _ => "inductive",
        };
        let result = if is_recursive {
            recursive(typs, &infos, derives)
        } else {
            single(typs, infos[0], derives)
        };
        // A type that cannot be declared stands as an opaque type
        let (decls, reason) = match result {
            Ok(decls) => (decls, String::new()),
            Err(reason) => {
                let decls = infos
                    .iter()
                    .flat_map(|info| opaque(&info.name, !derives.is_empty()))
                    .collect();
                (decls, reason)
            }
        };
        let records = component
            .iter()
            .zip(&infos)
            .map(|(idx, info)| Record {
                name: info.name.clone(),
                kind: "syntax",
                source: keys[*idx].0.clone(),
                form: if reason.is_empty() { form(info) } else { "placeholder" },
                reason: reason.clone(),
                file: ast::ModPath::default(),
            })
            .collect();
        blocks.push(Block {
            decls,
            layer: Layer::Typ,
            home: vec![keys[component[0]].1.clone()],
            is_recursive: component.len() > 1,
            records,
        });
    }
    blocks
}
