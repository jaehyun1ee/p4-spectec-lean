//! AL-to-AL passes that prepare a specification for Lean generation
//!
//! `apply` runs the first `count` passes in order:
//! explicit constructors, call flattening, iteration relations, and
//! failure relations.
//! `count_from_env` reads the count from `P4SPECTEC_AL_PASSES`,
//! so the `algo` command and the AL runner can switch passes on
//! without changing their default behavior.
//! With `P4SPECTEC_AL_CHECK` set, `apply` prints each invariant count.

pub mod check;
pub mod ctor;
pub mod flatten;
mod inclusion;
mod make;
pub mod unroll;
mod walk;

use crate::lang::al::ast::Spec;

/// Names the environment variable holding the number of passes to apply.
pub const ENV_PASSES: &str = "P4SPECTEC_AL_PASSES";
/// Names the environment variable that turns the invariant report on.
pub const ENV_CHECK: &str = "P4SPECTEC_AL_CHECK";

/// Reads the number of passes to apply, zero when unset.
pub fn count_from_env() -> usize {
    std::env::var(ENV_PASSES)
        .ok()
        .and_then(|count| count.parse().ok())
        .unwrap_or(0)
}

/// Applies the first `count` passes to an AL specification.
pub fn apply(mut spec: Spec, count: usize) -> Spec {
    let is_reported = std::env::var_os(ENV_CHECK).is_some();
    if count >= 1 {
        let (spec_ctor, stats) = ctor::apply(spec);
        spec = spec_ctor;
        if is_reported {
            eprintln!("[leanprep] pass 1: {stats:?}");
        }
    }
    if count >= 2 {
        let (spec_flat, stats) = flatten::apply(spec);
        spec = spec_flat;
        if is_reported {
            eprintln!("[leanprep] pass 2: {stats:?}");
        }
    }
    if count >= 3 {
        let (spec_unrolled, stats) = unroll::apply(spec);
        spec = spec_unrolled;
        if is_reported {
            eprintln!("[leanprep] pass 3: {stats:?}");
        }
    }
    if is_reported {
        report(&mut spec);
    }
    spec
}

/// Prints the invariant counts of a specification to standard error.
fn report(spec: &mut Spec) {
    let casts = check::casts(spec);
    eprintln!("[leanprep] casts: {}", casts.values().sum::<usize>());
    for (class, count) in &casts {
        eprintln!("[leanprep]   {class}: {count}");
    }
    eprintln!("[leanprep] nested calls: {}", flatten::nested(spec));
    eprintln!("[leanprep] iterated invocations: {}", unroll::iterated(spec));
    for (class, count) in &check::cast_positions(spec) {
        eprintln!("[leanprep]   position {class}: {count}");
    }
}
