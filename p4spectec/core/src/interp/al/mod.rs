//! Algorithmic-language execution over the composed runner context
//!
//! `AlInterp` runs AL definitions:
//! a relation call tries its rule paths in order, or all of them under `det`,
//! a function call tries its clauses;
//! `Unmatch` from one candidate moves on to the next, `Err` aborts.
//! `Config` toggles memoization, determinism checks, and call-boundary guards.

pub mod backtrack;
pub mod context;
mod prepare;

pub mod eval;

use crate::lang::{
    common::{Name, QId},
    data::value::flat::Value,
};

use crate::lang::al::ast;

use crate::runner::{Extern, Interface, Interpreter, InterpreterError, RunnerContext};

use crate::interp::shared::{cache::Cache, eval::Invoker};

use context::{Context, SpecEnv};

/// Configuration for the AL interpreter.
pub struct Config {
    /// Memoize pure calls.
    cache: bool,
    /// Require exactly one matching candidate.
    det: bool,
    /// Check argument and result types at call boundaries.
    guard: bool,
}

impl Config {
    pub fn new(cache: bool, det: bool, guard: bool) -> Self {
        Self { cache, det, guard }
    }
}

/// The AL interpreter: configuration plus the call cache.
pub struct AlInterp {
    config: Config,
    cache: Cache,
}

impl AlInterp {
    pub fn new(config: Config) -> Self {
        Self { config, cache: Cache::default() }
    }
}

impl<Iface: Interface, Ext: Extern> Interpreter<Iface, Ext> for AlInterp {
    type SpecEnv = SpecEnv;

    fn clear(&mut self) {
        self.cache.clear();
    }

    fn reset(&mut self) {
        self.cache = Cache::default();
    }

    fn eval_program(
        runner_ctx: &mut RunnerContext<'_, Self, Iface, Ext>,
        qid: &QId,
        program: Value,
    ) -> Result<Vec<Value>, InterpreterError> {
        Self::eval_rel(runner_ctx, qid, &[program])
    }

    fn eval_rel(
        runner_ctx: &mut RunnerContext<'_, Self, Iface, Ext>,
        qid: &QId,
        values: &[Value],
    ) -> Result<Vec<Value>, InterpreterError> {
        let ctx = Context::new(runner_ctx.spec_env());
        // Host values gain the injection constructors the relation's inputs declare
        let typs = eval::call::boundary_rel_typs(runner_ctx, &ctx, qid);
        let values_wrapped = typs.as_ref().map(|(boundary, typs_input, _)| {
            boundary.wrap_all(runner_ctx.arena_mut(), typs_input, values)
        });
        let values = values_wrapped.as_deref().unwrap_or(values);
        // Check the caller's inputs before running the definition
        eval::call::check_rel_inputs(
            runner_ctx.arena(),
            &ctx,
            qid,
            values,
            runner_ctx.interp().config.guard,
        )?;
        let values_output = Self::invoke_rel(runner_ctx, &ctx, qid, values)?;
        // The outputs lose them again before the host reads them
        Ok(match typs {
            Some((boundary, _, typs_output)) => {
                boundary.unwrap_all(runner_ctx.arena_mut(), &typs_output, &values_output)
            }
            None => values_output,
        })
    }

    fn eval_func(
        runner_ctx: &mut RunnerContext<'_, Self, Iface, Ext>,
        qid: &QId,
        targs: &[ast::Typ],
        values: &[Value],
    ) -> Result<Value, InterpreterError> {
        let ctx = Context::new(runner_ctx.spec_env());
        // Host values gain the injection constructors the instantiated parameters declare
        let typs = eval::call::boundary_func_typs(runner_ctx, &ctx, qid, Some(targs));
        let values_wrapped = typs.as_ref().map(|(boundary, typs_param, _)| {
            boundary.wrap_all(runner_ctx.arena_mut(), typs_param, values)
        });
        let values = values_wrapped.as_deref().unwrap_or(values);
        // Check the caller's inputs before running the definition
        eval::call::check_func_inputs(
            runner_ctx.arena(),
            &ctx,
            qid,
            targs,
            values,
            runner_ctx.interp().config.guard,
        )?;
        let value =
            Self::invoke_func(runner_ctx, &ctx, &Name::Qualified(qid.clone()), targs, values)?;
        // The result loses them again before the host reads it
        Ok(match typs {
            Some((boundary, _, typ_ret)) => {
                boundary.unwrap(runner_ctx.arena_mut(), &typ_ret, value)
            }
            None => value,
        })
    }
}
