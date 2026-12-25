//! Declared inclusions between variant types, recovered from flattened cases
//!
//! Elaboration flattens `syntax type = baseType | TUPLE type*` into the cases
//! `BOOL`, `INT`, and `TUPLE type*`, in declaration order.
//! `Reprs::new` segments each variant's cases back into its alternatives:
//! a run of cases that is exactly another variant's case list is an inclusion,
//! and a case the variant introduces itself stays its own.
//! At each position the longest matching variant wins,
//! so `typeOrVoid = type | VOID` includes `type`, not `baseType` inside it.
//! Each inclusion gets an injection constructor, a silent tag over one argument.

use std::{collections::HashMap, rc::Rc};

use crate::lang::{
    al::ast::*,
    common::{ds::map::NameMap, notation::atom::Atom, source::Span},
    data::{notation::tree, typ},
    traits::{eq::SyntaxEq, print::Print},
};

use crate::runtime::ops::typ::{Theta, subst_typ};

use crate::phrase;

// == Representations

/// The inclusion of one variant into another, with its constructor.
#[derive(Clone, Debug)]
pub struct Injection {
    /// The injection constructor, a tag over one argument.
    pub mixop: Rc<tree::Mixop>,
    /// The included type, over the including type's parameters.
    pub typ: Typ,
}

/// One alternative of a variant: a case of its own or an included variant.
#[derive(Clone, Debug)]
pub enum Ctor {
    Own(TypCase),
    Inj(Injection),
}

/// A variant with its flattened cases and its recovered alternatives.
#[derive(Clone, Debug)]
pub struct Repr {
    pub tparams: Vec<TParam>,
    /// The cases as elaboration flattened them.
    pub cases_flat: Vec<TypCase>,
    pub ctors: Vec<Ctor>,
}

/// The representation of every variant type of a specification.
#[derive(Default)]
pub struct Reprs {
    by_name: NameMap<Repr>,
    /// The number of foreign cases no variant's case list covered.
    pub unresolved: usize,
}

/// One step of a path of inclusions: the constructor and the included type.
#[derive(Clone, Debug)]
pub struct Step {
    pub mixop: Rc<tree::Mixop>,
    /// The included type, instantiated at the path's type arguments.
    pub typ: Typ,
}

// == Recovery

/// Keys a case by its shape and the type that introduced it.
fn case_key(typ_case: &TypCase) -> (tree::Mixop, String) {
    let mixop = typ_case.not_typ.node.mixop().as_ref().clone();
    (mixop, Print::to_string(&typ_case.typ_origin.node.name))
}

/// The type arguments at which `repr` occurs as the run starting at `typ_case`.
///
/// A variant without parameters occurs as itself;
/// one with parameters is instantiated only when the case names it as origin.
fn run_targs(name: &Name, repr: &Repr, typ_case: &TypCase) -> Option<Vec<Targ>> {
    if repr.tparams.is_empty() {
        return Some(Vec::new());
    }
    let origin = &typ_case.typ_origin.node;
    origin.name.syntax_eq(name).then(|| origin.targs.clone())
}

/// Builds the injection constructor `_NAME %` of an included type.
fn injection_mixop(name: &Name, mixops_taken: &[Rc<tree::Mixop>]) -> Rc<tree::Mixop> {
    let mut text = name.id().node.to_uppercase().replace('\'', "_");
    loop {
        let atom = phrase!(node: Atom::Tag(text.clone()), span: Span::default());
        let mixop = Rc::new(tree::Mixop::Seq(vec![tree::Mixop::Atom(atom), tree::Mixop::Arg]));
        // A variant may already use this tag for a case of its own
        if !mixops_taken.contains(&mixop) {
            return mixop;
        }
        text.push('_');
    }
}

impl Reprs {
    /// Recovers the alternatives of every variant in a specification.
    pub fn new(spec: &Spec) -> Self {
        // Collect the flattened variants in definition order
        let mut variants: Vec<(Name, Repr)> = Vec::new();
        for def in spec.iter().flat_map(|module| &module.defs) {
            let DefKind::Typ(TypDef::Defined(typ)) = &def.node else { continue };
            let DefTypKind::Variant(typ_cases) = &typ.def_typ.node else { continue };
            let repr =
                Repr { tparams: typ.tparams.clone(), cases_flat: typ_cases.clone(), ctors: vec![] };
            variants.push((Name::Qualified(typ.qid.clone()), repr));
        }
        // Index the variants by their first case, to find runs quickly
        let mut idxs_by_first: HashMap<(tree::Mixop, String), Vec<usize>> = HashMap::new();
        for (idx, (_, repr)) in variants.iter().enumerate() {
            if let Some(typ_case) = repr.cases_flat.first() {
                idxs_by_first
                    .entry(case_key(typ_case))
                    .or_default()
                    .push(idx);
            }
        }
        // Segment each variant's cases into own cases and included variants
        let mut unresolved = 0;
        let mut ctors_by_idx = Vec::with_capacity(variants.len());
        for (name, repr) in &variants {
            let cases = &repr.cases_flat;
            let mut ctors: Vec<Ctor> = Vec::new();
            let mut pos = 0;
            while pos < cases.len() {
                // Find the longest other variant that is exactly the next run
                let mut best: Option<(usize, Vec<Targ>)> = None;
                for &idx in idxs_by_first
                    .get(&case_key(&cases[pos]))
                    .into_iter()
                    .flatten()
                {
                    let (name_inner, repr_inner) = &variants[idx];
                    let len = repr_inner.cases_flat.len();
                    let is_shape_run = !name_inner.syntax_eq(name)
                        && len < cases.len()
                        && pos + len <= cases.len()
                        && repr_inner.cases_flat.iter().zip(&cases[pos..]).all(
                            |(case_inner, case_outer)| case_key(case_inner) == case_key(case_outer),
                        );
                    let is_longer = best
                        .as_ref()
                        .is_none_or(|(idx_best, _)| len > variants[*idx_best].1.cases_flat.len());
                    if !is_shape_run || !is_longer {
                        continue;
                    }
                    // The run must also carry the variant's argument types
                    let Some(targs) = run_targs(name_inner, repr_inner, &cases[pos]) else {
                        continue;
                    };
                    let Ok(theta) = Theta::from_lists(&repr_inner.tparams, &targs) else {
                        continue;
                    };
                    let is_typed_run = repr_inner.cases_flat.iter().zip(&cases[pos..]).all(
                        |(case_inner, case_outer)| {
                            let typs_inner = case_inner.not_typ.node.args();
                            let typs_outer = case_outer.not_typ.node.args();
                            typs_inner
                                .iter()
                                .zip(typs_outer)
                                .all(|(typ_inner, typ_outer)| {
                                    subst_typ(&|id| theta.get(id), typ_inner)
                                        .is_ok_and(|typ_inner| typ_inner.syntax_eq(typ_outer))
                                })
                        },
                    );
                    if is_typed_run {
                        best = Some((idx, targs));
                    }
                }
                match best {
                    // An included variant covers its whole run
                    Some((idx, targs)) => {
                        let (name_inner, repr_inner) = &variants[idx];
                        let mixops_taken: Vec<_> = cases
                            .iter()
                            .map(|typ_case| typ_case.not_typ.node.mixop().clone())
                            .chain(ctors.iter().filter_map(|ctor| match ctor {
                                Ctor::Inj(injection) => Some(injection.mixop.clone()),
                                Ctor::Own(_) => None,
                            }))
                            .collect();
                        ctors.push(Ctor::Inj(Injection {
                            mixop: injection_mixop(name_inner, &mixops_taken),
                            typ: typ::make::var(name_inner.clone(), targs),
                        }));
                        pos += repr_inner.cases_flat.len();
                    }
                    // A case the variant introduces, or one no variant accounts for
                    None => {
                        if !cases[pos].typ_origin.node.name.syntax_eq(name) {
                            unresolved += 1;
                        }
                        ctors.push(Ctor::Own(cases[pos].clone()));
                        pos += 1;
                    }
                }
            }
            ctors_by_idx.push(ctors);
        }
        let mut by_name = NameMap::new();
        for ((name, mut repr), ctors) in variants.into_iter().zip(ctors_by_idx) {
            repr.ctors = ctors;
            by_name.insert(name, repr);
        }
        Self { by_name, unresolved }
    }

    /// The representation of a variant type, if `name` is one.
    pub fn get(&self, name: &Name) -> Option<&Repr> {
        self.by_name.get(name)
    }

    /// The number of variants that include another, and of inclusions in all.
    pub fn counts(&self) -> (usize, usize) {
        let counts: Vec<_> = self
            .by_name
            .iter()
            .map(|(_, repr)| repr.injections().count())
            .filter(|count| *count > 0)
            .collect();
        (counts.len(), counts.iter().sum())
    }

    /// The inclusions leading from the variant type `typ_outer` down to `name_inner`.
    ///
    /// Returns the steps from the outside in, empty when the two are the same,
    /// and `None` when no declared inclusions connect them.
    pub fn path(&self, typ_outer: &Typ, name_inner: &Name) -> Option<Vec<Step>> {
        let TypKind::Var(name_outer, targs) = &typ_outer.node else { return None };
        if name_outer.syntax_eq(name_inner) {
            return Some(Vec::new());
        }
        let repr = self.get(name_outer)?;
        let theta = Theta::from_lists(&repr.tparams, targs).ok()?;
        for injection in repr.injections() {
            // Instantiate the included type before descending into it
            let typ_step = subst_typ(&|id| theta.get(id), &injection.typ).ok()?;
            if let Some(mut path) = self.path(&typ_step, name_inner) {
                path.insert(0, Step { mixop: injection.mixop.clone(), typ: typ_step });
                return Some(path);
            }
        }
        None
    }
}

impl Repr {
    /// The inclusions among the alternatives.
    pub fn injections(&self) -> impl Iterator<Item = &Injection> {
        self.ctors.iter().filter_map(|ctor| match ctor {
            Ctor::Inj(injection) => Some(injection),
            Ctor::Own(_) => None,
        })
    }

    /// Whether the flattened cases contain a case of this shape.
    pub fn has_flat(&self, mixop: &tree::Mixop) -> bool {
        self.cases_flat
            .iter()
            .any(|typ_case| typ_case.not_typ.node.mixop().as_ref() == mixop)
    }
}
