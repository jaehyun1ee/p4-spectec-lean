//! Shared interpreter environments, failures, state, and evaluation
//!
//! `prepare` resolves identifiers to frame slots once per definition;
//! `eval` then evaluates prepared syntax against a `context` implementation,
//! returning `backtrack` results whose failures carry `error` traces;
//! `cache` memoizes pure calls;
//! `boundary` converts values between the host and a specification
//! whose variant inclusions are explicit constructors.

pub mod backtrack;
pub mod boundary;
pub mod cache;
pub mod context;
pub mod error;
pub mod eval;
pub mod prepare;
pub mod util;
