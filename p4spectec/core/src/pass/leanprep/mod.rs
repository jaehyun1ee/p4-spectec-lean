//! AL-to-AL passes that prepare a specification for Lean generation
//!
//! `analyze` reads a specification without changing it:
//! pass 0 checks the target hints and pass 4 classifies each otherwise.
//! `apply` then runs the first `count` rewriting passes in order:
//! explicit constructors, call flattening, and iteration helpers.
//! `count_from_env` reads the count from `P4SPECTEC_AL_PASSES`,
//! so the `algo` command and the AL runner can switch passes on
//! without changing their default behavior.
//! With `P4SPECTEC_AL_CHECK` set, `apply` prints each invariant count
//! and what `analyze` finds.

pub mod ctor;
pub mod flatten;
pub mod hint;
pub mod prop;
pub mod unroll;
pub(crate) mod util;

use crate::lang::al::ast::Spec;

use prop::otherwise;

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

/// What the reading passes find in a specification.
#[derive(Debug)]
pub struct Analysis {
    pub targets: hint::Targets,
    pub negations: otherwise::Negations,
    /// Otherwise rules that pass 4 could not classify, with the reason.
    pub unclassified: Vec<String>,
}

/// Checks the target hints and classifies each otherwise.
///
/// Fails on a hint error, since the classification needs the targets.
pub fn analyze(spec: &Spec) -> Result<Analysis, Vec<String>> {
    // Pass 0: read and check the hints
    let targets = hint::collect(spec)?;
    // Pass 4: classify the otherwise of each `hint(prop)` definition
    let (negations, unclassified) = otherwise::classify(spec, &targets);
    Ok(Analysis { targets, negations, unclassified })
}

/// Prints what `analyze` finds to standard error.
fn report_analysis(spec: &Spec) {
    match analyze(spec) {
        Ok(analysis) => {
            let count = |is_counted: fn(&hint::Target) -> bool| {
                analysis
                    .targets
                    .values()
                    .filter(|target| is_counted(target))
                    .count()
            };
            eprintln!(
                "[leanprep] targets: {} prop, {} itree, {} both",
                count(|target| target.prop),
                count(|target| target.itree),
                count(|target| target.prop && target.itree),
            );
            for (text, negation) in &analysis.negations.otherwise {
                eprintln!("[leanprep] otherwise {text}: {negation:?}");
            }
            eprintln!("[leanprep] assumed to conclude: {:?}", analysis.negations.assumed);
            for error in &analysis.unclassified {
                eprintln!("[leanprep] unclassified {error}");
            }
        }
        Err(errors) => {
            eprintln!("[leanprep] analysis: {} errors", errors.len());
            for error in &errors {
                eprintln!("[leanprep]   {error}");
            }
        }
    }
}

/// Applies the first `count` rewriting passes to an AL specification.
pub fn apply(mut spec: Spec, count: usize) -> Spec {
    let is_reported = std::env::var_os(ENV_CHECK).is_some();
    if is_reported {
        report_analysis(&spec);
    }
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
    let casts = util::check::casts(spec);
    eprintln!("[leanprep] casts: {}", casts.values().sum::<usize>());
    for (class, count) in &casts {
        eprintln!("[leanprep]   {class}: {count}");
    }
    eprintln!("[leanprep] nested calls: {}", flatten::nested(spec));
    eprintln!("[leanprep] iterated invocations: {}", unroll::iterated(spec));
    for (class, count) in &util::check::cast_positions(spec) {
        eprintln!("[leanprep]   position {class}: {count}");
    }
}
