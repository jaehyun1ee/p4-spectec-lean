//! Value conversion between the host and a specification with injections
//!
//! Pass 1 of `pass::leanprep` turns `syntax type = baseType | TUPLE type*`
//! into `syntax type = _BASETYPE baseType | TUPLE type*`,
//! but the P4 parser, builtins, and externs still build and read `BOOL`
//! where the specification now expects `_BASETYPE BOOL`.
//! `Boundary::wrap` adds the injection constructors a declared type asks for
//! to a host value, and `Boundary::unwrap` removes them again;
//! both follow the type, so a type parameter leaves its values untouched.
//! `Boundary::from_spec` returns `None` for a specification without
//! injections, which then pays nothing.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::lang::{
    common::Name,
    data::{
        arena::Arena,
        intern::CanonId,
        notation::{MixopArena, flat},
        value::flat::{Value, ValueField, ValueKind},
    },
    traits::print::Print,
};

use crate::lang::al::ast as source;

use crate::lang::il::ast::{DefTypKind, Typ, TypKind};

use crate::pass::leanprep::ctor::is_injection;

use crate::runtime::{
    envs::elab::TDEnv,
    ops::typ::{Theta, expand_typ, subst_typ},
    typdef::TypeDef,
};

// = Boundary tables

/// A case as loaded: its shape, argument types, and whether it is an injection.
type CaseRow = (flat::Mixop, Vec<Typ>, bool);

/// A case shape up to source locations, comparable across parser and specification.
type CaseId = CanonId<flat::MixopKind>;

/// The direction of a conversion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Direction {
    /// From the host's flat cases to the specification's injections.
    Wrap,
    /// From the specification's injections to the host's flat cases.
    Unwrap,
}

/// An included variant: its constructor, its type, and the cases it covers.
#[derive(Debug)]
struct Injection {
    mixop: flat::Mixop,
    /// The constructor's shape, for recognizing it on a value.
    id: CaseId,
    /// The included type, over the including type's parameters.
    typ: Typ,
    /// The host cases a value of the included type may have.
    cases: HashSet<CaseId>,
}

/// A variant with injections: its own cases and its included variants.
#[derive(Debug)]
struct Variant {
    /// Argument types of the variant's own cases, by case shape.
    cases_own: HashMap<CaseId, Vec<Typ>>,
    injections: Vec<Injection>,
}

/// The conversion tables of one specification.
#[derive(Debug)]
pub struct Boundary {
    tdenv: TDEnv,
    /// Variants by printed name.
    variants: HashMap<String, Variant>,
    /// Printed names of the types whose values differ across the boundary.
    names_affected: HashSet<String>,
    /// Conversions already made, by direction, value, and printed type.
    ///
    /// Values are shared, so a store that crosses the boundary again
    /// costs one lookup instead of a walk over all of it.
    memo: RefCell<HashMap<(Direction, Value, String), Value>>,
}

// = Construction

/// Collects the printed names of the types a type mentions.
fn typ_names(typ: &Typ, names: &mut HashSet<String>) {
    match &typ.node {
        TypKind::Bool | TypKind::Num(_) | TypKind::Text | TypKind::Func(_) => {}
        TypKind::Var(name, targs) => {
            names.insert(Print::to_string(name));
            targs.iter().for_each(|targ| typ_names(targ, names));
        }
        TypKind::Tuple(typs) => typs.iter().for_each(|typ| typ_names(typ, names)),
        TypKind::Iter(typ, _) => typ_names(typ, names),
    }
}

impl Boundary {
    /// Builds the tables of a specification, or `None` when it has no injections.
    pub fn from_spec(arena_mixop: &mut MixopArena, spec: &source::Spec) -> Option<Self> {
        let mut tdenv = TDEnv::new();
        // Record each variant's cases and the type names every definition mentions
        let mut cases_by_name: HashMap<String, Vec<CaseRow>> = HashMap::new();
        let mut names_by_name: HashMap<String, HashSet<String>> = HashMap::new();
        for def in spec.iter().flat_map(|module| &module.defs) {
            let source::DefKind::Typ(typdef) = &def.node else { continue };
            let typdef = match typdef {
                source::TypDef::Extern(typdef) => {
                    tdenv.insert(Name::Qualified(typdef.qid.clone()), TypeDef::Extern);
                    continue;
                }
                source::TypDef::Defined(typdef) => typdef,
            };
            let name = Name::Qualified(typdef.qid.clone());
            let text_name = Print::to_string(&name);
            let mut names = HashSet::new();
            match &typdef.def_typ.node {
                DefTypKind::Plain(typ) => typ_names(typ, &mut names),
                DefTypKind::Struct(fields) => {
                    fields
                        .iter()
                        .for_each(|field| typ_names(&field.typ, &mut names));
                }
                DefTypKind::Variant(typ_cases) => {
                    let mut cases = Vec::with_capacity(typ_cases.len());
                    for typ_case in typ_cases {
                        let typs_arg = typ_case.not_typ.node.args().to_vec();
                        typs_arg.iter().for_each(|typ| typ_names(typ, &mut names));
                        let mixop = arena_mixop
                            .intern(typ_case.not_typ.node.mixop())
                            .expect("specification mixops fit in 32-bit shape handles");
                        cases.push((mixop, typs_arg, is_injection(typ_case)));
                    }
                    cases_by_name.insert(text_name.clone(), cases);
                }
            }
            names_by_name.insert(text_name, names);
            let typdef = TypeDef::Defined(typdef.tparams.clone(), Box::new(typdef.def_typ.clone()));
            tdenv.insert(name, typdef);
        }
        let has_injection = cases_by_name
            .values()
            .flatten()
            .any(|(_, _, is_injection)| *is_injection);
        if !has_injection {
            return None;
        }
        // Compute the host cases of every variant through its injections
        let mut cases_host: HashMap<String, HashSet<CaseId>> = HashMap::new();
        let names: Vec<String> = cases_by_name.keys().cloned().collect();
        for text_name in &names {
            Self::host_cases(arena_mixop, &cases_by_name, text_name, &mut cases_host);
        }
        let mut variants = HashMap::new();
        for (text_name, cases) in &cases_by_name {
            if !cases.iter().any(|(_, _, is_injection)| *is_injection) {
                continue;
            }
            let mut variant = Variant { cases_own: HashMap::new(), injections: Vec::new() };
            for (mixop, typs_arg, is_injection) in cases {
                if *is_injection {
                    let typ = typs_arg[0].clone();
                    let TypKind::Var(name_inner, _) = &typ.node else {
                        unreachable!("an injection wraps a named variant")
                    };
                    let cases = cases_host
                        .get(&Print::to_string(name_inner))
                        .cloned()
                        .unwrap_or_default();
                    let id = arena_mixop.canon_id(*mixop);
                    variant
                        .injections
                        .push(Injection { mixop: *mixop, id, typ, cases });
                } else {
                    variant
                        .cases_own
                        .insert(arena_mixop.canon_id(*mixop), typs_arg.clone());
                }
            }
            variants.insert(text_name.clone(), variant);
        }
        // A type is affected when it has injections or mentions an affected type
        let mut names_affected: HashSet<String> = variants.keys().cloned().collect();
        loop {
            let names_new: Vec<String> = names_by_name
                .iter()
                .filter(|(text_name, names)| {
                    !names_affected.contains(*text_name)
                        && names.iter().any(|name| names_affected.contains(name))
                })
                .map(|(text_name, _)| text_name.clone())
                .collect();
            if names_new.is_empty() {
                break;
            }
            names_affected.extend(names_new);
        }
        Some(Self { tdenv, variants, names_affected, memo: RefCell::new(HashMap::new()) })
    }

    /// Computes the host cases of the variant `text_name`, memoized in `cases_host`.
    fn host_cases(
        arena_mixop: &MixopArena,
        cases_by_name: &HashMap<String, Vec<CaseRow>>,
        text_name: &str,
        cases_host: &mut HashMap<String, HashSet<CaseId>>,
    ) {
        if cases_host.contains_key(text_name) {
            return;
        }
        let Some(cases) = cases_by_name.get(text_name) else { return };
        let mut mixops = HashSet::new();
        for (mixop, typs_arg, is_injection) in cases {
            // An injection contributes the host cases of the type it includes
            if *is_injection {
                let TypKind::Var(name_inner, _) = &typs_arg[0].node else { continue };
                let text_inner = Print::to_string(name_inner);
                Self::host_cases(arena_mixop, cases_by_name, &text_inner, cases_host);
                mixops.extend(cases_host.get(&text_inner).into_iter().flatten().copied());
            } else {
                mixops.insert(arena_mixop.canon_id(*mixop));
            }
        }
        cases_host.insert(text_name.to_owned(), mixops);
    }

    // = Conversion

    /// Forgets the conversions made, whose handles a value reset invalidates.
    pub fn clear(&self) {
        self.memo.borrow_mut().clear();
    }

    /// Adds the injection constructors `typ` asks for to a host value.
    pub fn wrap(&self, arena: &mut Arena, typ: &Typ, value: Value) -> Value {
        self.convert(Direction::Wrap, arena, typ, value)
    }

    /// Removes the injection constructors of `typ` from a specification value.
    pub fn unwrap(&self, arena: &mut Arena, typ: &Typ, value: Value) -> Value {
        self.convert(Direction::Unwrap, arena, typ, value)
    }

    /// Converts each value against its type.
    pub fn wrap_all(&self, arena: &mut Arena, typs: &[Typ], values: &[Value]) -> Vec<Value> {
        typs.iter()
            .zip(values)
            .map(|(typ, value)| self.wrap(arena, typ, *value))
            .collect()
    }

    /// Converts each value against its type.
    pub fn unwrap_all(&self, arena: &mut Arena, typs: &[Typ], values: &[Value]) -> Vec<Value> {
        typs.iter()
            .zip(values)
            .map(|(typ, value)| self.unwrap(arena, typ, *value))
            .collect()
    }

    /// Whether values of `typ` differ across the boundary.
    fn is_affected(&self, typ: &Typ) -> bool {
        match &typ.node {
            TypKind::Bool | TypKind::Num(_) | TypKind::Text | TypKind::Func(_) => false,
            TypKind::Var(name, targs) => {
                self.names_affected.contains(&Print::to_string(name))
                    || targs.iter().any(|targ| self.is_affected(targ))
            }
            TypKind::Tuple(typs) => typs.iter().any(|typ| self.is_affected(typ)),
            TypKind::Iter(typ, _) => self.is_affected(typ),
        }
    }

    /// Converts each of `values` against the matching type of `typs`.
    fn convert_all(
        &self,
        direction: Direction,
        arena: &mut Arena,
        typs: &[Typ],
        values: &[Value],
    ) -> Vec<Value> {
        typs.iter()
            .zip(values)
            .map(|(typ, value)| self.convert(direction, arena, typ, *value))
            .collect()
    }

    /// Converts a value against its declared type, reusing an earlier result.
    fn convert(&self, direction: Direction, arena: &mut Arena, typ: &Typ, value: Value) -> Value {
        if !self.is_affected(typ) {
            return value;
        }
        let key = (direction, value, Print::to_string(typ));
        if let Some(value_memo) = self.memo.borrow().get(&key) {
            return *value_memo;
        }
        let value_new = self.convert_fresh(direction, arena, typ, value);
        self.memo.borrow_mut().insert(key, value_new);
        value_new
    }

    /// Converts a value against its declared type.
    fn convert_fresh(
        &self,
        direction: Direction,
        arena: &mut Arena,
        typ: &Typ,
        value: Value,
    ) -> Value {
        // A type naming a parameter is opaque
        let Ok(typ) = expand_typ(&self.tdenv, typ) else { return value };
        let typ_note = arena.value.typ(value.note).clone();
        let span = *arena.value.span(value.span);
        match (&typ.node, arena.value.kind(value.node)) {
            (TypKind::Var(name, targs), ValueKind::Case(value_case)) => {
                let mixop = *value_case.mixop();
                let id = arena.mixop.canon_id(mixop);
                let values_arg = value_case.args().to_vec();
                let Some(TypeDef::Defined(tparams, def_typ)) = self.tdenv.get(name) else {
                    return value;
                };
                let Ok(theta) = Theta::from_lists(tparams, targs) else { return value };
                let instantiate = |typ: &Typ| {
                    subst_typ(&|id| theta.get(id), typ).expect("case argument types instantiate")
                };
                // A variant without injections still converts its arguments
                let Some(variant) = self.variants.get(&Print::to_string(name)) else {
                    let DefTypKind::Variant(typ_cases) = &def_typ.node else { return value };
                    let typ_case = typ_cases.iter().find(|typ_case| {
                        typ_case.not_typ.node.mixop().as_ref() == &mixop.into_tree(&arena.mixop)
                    });
                    let Some(typ_case) = typ_case else { return value };
                    let typs_arg: Vec<Typ> = typ_case
                        .not_typ
                        .node
                        .args()
                        .iter()
                        .map(instantiate)
                        .collect();
                    return self.rebuild_case(
                        direction,
                        arena,
                        &typs_arg,
                        mixop,
                        &values_arg,
                        value,
                    );
                };
                // An own case keeps its shape and converts its arguments
                if let Some(typs_arg) = variant.cases_own.get(&id) {
                    let typs_arg: Vec<Typ> = typs_arg.iter().map(instantiate).collect();
                    return self.rebuild_case(
                        direction,
                        arena,
                        &typs_arg,
                        mixop,
                        &values_arg,
                        value,
                    );
                }
                match direction {
                    // A host case of an included type gains its constructor
                    Direction::Wrap => {
                        let Some(injection) = variant
                            .injections
                            .iter()
                            .find(|injection| injection.cases.contains(&id))
                        else {
                            return value;
                        };
                        let value_inner =
                            self.convert(direction, arena, &instantiate(&injection.typ), value);
                        let mixfix =
                            flat::Mixfix::new(&arena.mixop, injection.mixop, vec![value_inner])
                                .expect("an injection constructor takes one argument");
                        Value::new(arena, ValueKind::Case(mixfix), typ_note, span)
                            .expect("arena has room for a converted value")
                    }
                    // An injection constructor gives way to its content
                    Direction::Unwrap => {
                        let Some(injection) = variant
                            .injections
                            .iter()
                            .find(|injection| injection.id == id)
                        else {
                            return value;
                        };
                        self.convert(direction, arena, &instantiate(&injection.typ), values_arg[0])
                    }
                }
            }
            (TypKind::Var(name, targs), ValueKind::Struct(value_fields)) => {
                let Some(TypeDef::Defined(tparams, def_typ)) = self.tdenv.get(name) else {
                    return value;
                };
                let DefTypKind::Struct(typ_fields) = &def_typ.node else { return value };
                let Ok(theta) = Theta::from_lists(tparams, targs) else { return value };
                let value_fields: Vec<(_, Value)> = value_fields
                    .iter()
                    .map(|field| (field.atom.clone(), field.value))
                    .collect();
                let mut is_changed = false;
                let mut fields = Vec::with_capacity(value_fields.len());
                for ((atom, value_field), typ_field) in value_fields.into_iter().zip(typ_fields) {
                    let typ_field = subst_typ(&|id| theta.get(id), &typ_field.typ)
                        .expect("field types instantiate");
                    let value_new = self.convert(direction, arena, &typ_field, value_field);
                    is_changed |= value_new != value_field;
                    fields.push(ValueField { atom, value: value_new });
                }
                if !is_changed {
                    return value;
                }
                Value::new(arena, ValueKind::Struct(fields), typ_note, span)
                    .expect("arena has room for a converted value")
            }
            (TypKind::Tuple(typs), ValueKind::Tuple(values)) => {
                let values = values.clone();
                let values_new = self.convert_all(direction, arena, typs, &values);
                if values_new == values {
                    return value;
                }
                Value::new(arena, ValueKind::Tuple(values_new), typ_note, span)
                    .expect("arena has room for a converted value")
            }
            (TypKind::Iter(typ_elem, _), ValueKind::Opt(Some(value_elem))) => {
                let value_elem = *value_elem;
                let value_new = self.convert(direction, arena, typ_elem, value_elem);
                if value_new == value_elem {
                    return value;
                }
                Value::new(arena, ValueKind::Opt(Some(value_new)), typ_note, span)
                    .expect("arena has room for a converted value")
            }
            (TypKind::Iter(typ_elem, _), ValueKind::List(values)) => {
                let values = values.clone();
                let values_new: Vec<Value> = values
                    .iter()
                    .map(|value| self.convert(direction, arena, typ_elem, *value))
                    .collect();
                if values_new == values {
                    return value;
                }
                Value::new(arena, ValueKind::List(values_new), typ_note, span)
                    .expect("arena has room for a converted value")
            }
            _ => value,
        }
    }

    /// Rebuilds a case with converted arguments, or returns it unchanged.
    fn rebuild_case(
        &self,
        direction: Direction,
        arena: &mut Arena,
        typs_arg: &[Typ],
        mixop: flat::Mixop,
        values_arg: &[Value],
        value: Value,
    ) -> Value {
        let values_new = self.convert_all(direction, arena, typs_arg, values_arg);
        if values_new == values_arg {
            return value;
        }
        let typ_note = arena.value.typ(value.note).clone();
        let span = *arena.value.span(value.span);
        let mixfix = flat::Mixfix::new(&arena.mixop, mixop, values_new)
            .expect("converted arguments keep the case arity");
        Value::new(arena, ValueKind::Case(mixfix), typ_note, span)
            .expect("arena has room for a converted value")
    }
}
