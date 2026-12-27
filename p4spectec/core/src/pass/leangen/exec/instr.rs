//! Instructions of a structured definition as one `OptionT m` computation
//!
//! The instructions of a block are alternatives tried in order: `a <|> b`.
//! One alternative is a `do` block that an instruction extends:
//! a condition appends `SpecTec.check c`, a binding appends `let p := e`,
//! a relation invocation appends `let p ← call (Exec.Req.R x)`,
//! and a result ends the block with `pure v`.
//! Whatever does not match or hold is `failure`, which `<|>` recovers from.
//!
//! `Ctx::block` translates a block and `Ctx::body` a whole definition,
//! whose otherwise block is one more alternative after its body.

use std::collections::HashMap;

use crate::lang::{hints::input::InputHint, sl::ast::*};

use super::super::{
    ast::{self, Stmt, Term},
    support, table,
    typ::Res,
};
use super::exp::{Ctx, check, failure, pure, tuple};

/// Ends a `do` block of statements with a term.
fn seq(mut stmts: Vec<Stmt>, term: Term) -> Term {
    if stmts.is_empty() {
        return term;
    }
    // A final `do` block continues the statements
    match term {
        Term::Do(stmts_last) => stmts.extend(stmts_last),
        term => stmts.push(Stmt::Term(term)),
    }
    Term::Do(stmts)
}

/// Splits the arguments of a relation into its inputs and its outputs.
fn split<'e>(not_exp: &'e NotExp, input_hint: &InputHint) -> (Vec<&'e Exp>, Vec<&'e Exp>) {
    let mut exps_input = Vec::new();
    let mut exps_output = Vec::new();
    for (idx, exp) in not_exp.args().iter().enumerate() {
        let is_input = input_hint
            .indices()
            .iter()
            .any(|idx_input| idx_input.node == idx);
        if is_input { exps_input.push(exp) } else { exps_output.push(exp) }
    }
    (exps_input, exps_output)
}

impl Ctx<'_> {
    /// Translates a block in a scope and a `do` block of its own.
    pub(super) fn nested(&mut self, block: &Block) -> Res<Term> {
        self.scopes.push(HashMap::new());
        let stmts_outer = std::mem::take(&mut self.stmts);
        let term = self.block(block);
        let stmts = std::mem::replace(&mut self.stmts, stmts_outer);
        self.scopes.pop();
        Ok(seq(stmts, term?))
    }

    /// Translates a block: one instruction continues, several are alternatives.
    pub(super) fn block(&mut self, block: &Block) -> Res<Term> {
        self.alternatives(block.instrs.iter())
    }

    /// Translates instructions tried in order.
    pub(super) fn alternatives<'i>(
        &mut self,
        instrs: impl ExactSizeIterator<Item = &'i Instr>,
    ) -> Res<Term> {
        let count = instrs.len();
        let mut terms = Vec::new();
        for instr in instrs {
            // The only instruction continues the statements so far
            if count == 1 {
                return self.instr(instr);
            }
            self.scopes.push(HashMap::new());
            let stmts_outer = std::mem::take(&mut self.stmts);
            let term = self.instr(instr);
            let stmts = std::mem::replace(&mut self.stmts, stmts_outer);
            self.scopes.pop();
            terms.push(seq(stmts, term?));
        }
        if terms.is_empty() {
            return Ok(failure());
        }
        self.stats.count("tree: alternatives");
        Ok(Term::OrElse(terms))
    }

    /// Translates a test under its iterations: it holds for every element.
    fn cond_iter(
        &mut self,
        exp_iters: &[ExpIter],
        leaf: &mut dyn FnMut(&mut Self) -> Res<Term>,
    ) -> Res<Term> {
        let Some((exp_iter, exp_iters_inner)) = exp_iters.split_last() else {
            return leaf(self);
        };
        let vars: Vec<&Var> = exp_iter.vars.iter().collect();
        let term_all =
            self.mapped(exp_iter.iter, &vars, &mut |ctx| ctx.cond_iter(exp_iters_inner, leaf))?;
        Ok(match exp_iter.iter {
            Iter::List => Term::app_lib("List.all", vec![term_all, Term::lib("id")]),
            Iter::Opt => Term::app_lib("Option.all", vec![Term::lib("id"), term_all]),
        })
    }

    /// Runs a binding under its iterations and binds the wholes it collects.
    ///
    /// `leaf` appends the statements that bind the element variables.
    fn bind_iter(
        &mut self,
        instr_iters: &[InstrIter],
        leaf: &mut dyn FnMut(&mut Self) -> Res<()>,
    ) -> Res<()> {
        let Some((instr_iter, instr_iters_inner)) = instr_iters.split_last() else {
            return leaf(self);
        };
        let InstrIter { iter, vars_bound, vars_bind } = instr_iter;
        let vars: Vec<&Var> = vars_bound.iter().collect();
        // Each round returns the elements it bound
        let mut names_elem = Vec::new();
        let term_all = self.mapped(*iter, &vars, &mut |ctx| {
            ctx.bind_iter(instr_iters_inner, leaf)?;
            names_elem.clear();
            for var in vars_bind {
                let key = (table::key(&var.name), var.iters.clone());
                let name = ctx
                    .lookup(&key)
                    .ok_or_else(|| format!("an iteration that does not bind {}", key.0))?;
                names_elem.push(Term::Name(name));
            }
            Ok(tuple(names_elem.clone()))
        })?;
        let map = match iter {
            Iter::List => "List.map",
            Iter::Opt => "Option.map",
        };
        // Bind the whole of each variable from the collected rounds
        match vars_bind.as_slice() {
            [] => self.stmts.push(Stmt::Let(Term::Wild, term_all)),
            [var] => {
                let mut iters = var.iters.clone();
                iters.push(*iter);
                let name_whole = self.declare(&var.name, &iters);
                self.stmts.push(Stmt::Let(Term::Name(name_whole), term_all));
            }
            vars_bind => {
                let name_all = self.fresh("rs");
                self.stmts
                    .push(Stmt::Let(Term::Name(name_all.clone()), term_all));
                let pat = Term::Tuple(names_elem.clone());
                for (var, term_elem) in vars_bind.iter().zip(&names_elem) {
                    let mut iters = var.iters.clone();
                    iters.push(*iter);
                    let name_whole = self.declare(&var.name, &iters);
                    let term_fun =
                        Term::Lam(vec![(pat.clone(), Term::Wild)], Box::new(term_elem.clone()));
                    let term_whole =
                        Term::app_lib(map, vec![term_fun, Term::Name(name_all.clone())]);
                    self.stmts
                        .push(Stmt::Let(Term::Name(name_whole), term_whole));
                }
            }
        }
        Ok(())
    }

    /// Translates the test of a case of a case analysis on `term`.
    fn guard(&mut self, term: Term, exp: &Exp, guard: &Guard) -> Res<Term> {
        match guard {
            Guard::Bool(true) => Ok(term),
            Guard::Bool(false) => Ok(Term::BNot(Box::new(term))),
            Guard::Cmp(op, op_typ, exp_r) => self.cmp(op, *op_typ, exp, exp_r),
            Guard::Sub(_) => Err("a subtype test, which pass 1 removes".to_string()),
            Guard::Match(pattern) => self.matches(term, &exp.note, pattern),
            Guard::Mem(exp_list) => {
                let term_list = self.exp(exp_list)?;
                Ok(Term::app_lib("List.contains", vec![term_list, term]))
            }
        }
    }

    /// Translates one instruction: appends its statements and returns its last term.
    fn instr(&mut self, instr: &Instr) -> Res<Term> {
        match &instr.node {
            // A condition that fails ends the alternative
            InstrKind::If(instr) => {
                self.stats.count("tree instr: if");
                let term_cond = self.cond_iter(&instr.iter_exps, &mut |ctx| ctx.exp(&instr.exp))?;
                self.stmts.push(check(term_cond));
                self.block(&instr.block)
            }
            // Run the relation and look at whether it produced a result
            InstrKind::Hold(instr) => {
                self.stats.count("tree instr: if holds");
                let term_cond = self.cond_iter(&instr.iter_exps, &mut |ctx| {
                    let exps_input: Vec<&Exp> = instr.not_exp.args().iter().collect();
                    let term_request = ctx.request_rel(&instr.qid, &exps_input)?;
                    let name_answer = ctx.fresh("o");
                    let term_attempt =
                        Term::app(Term::Name(support::attempt()), vec![term_request]);
                    ctx.stmts
                        .push(Stmt::Bind(Term::Name(name_answer.clone()), term_attempt));
                    Ok(Term::app_lib("Option.isSome", vec![Term::Name(name_answer)]))
                })?;
                match &instr.hold_case {
                    HoldCase::Both(block_hold, block_not) => {
                        let term_hold = self.nested(block_hold)?;
                        let term_not = self.nested(block_not)?;
                        Ok(Term::If(Box::new(term_cond), Box::new(term_hold), Box::new(term_not)))
                    }
                    HoldCase::Hold(block, _) => {
                        self.stmts.push(check(term_cond));
                        self.block(block)
                    }
                    HoldCase::NotHold(block, _) => {
                        self.stmts.push(check(Term::BNot(Box::new(term_cond))));
                        self.block(block)
                    }
                }
            }
            // The first case whose test holds decides; no case is failure
            InstrKind::Case(instr) => {
                self.stats.count("tree instr: case");
                let term = self.exp(&instr.exp)?;
                if let [case] = instr.cases.as_slice() {
                    let term_guard = self.guard(term, &instr.exp, &case.guard)?;
                    self.stmts.push(check(term_guard));
                    return self.block(&case.block);
                }
                let mut branches = Vec::new();
                for case in &instr.cases {
                    let term_guard = self.guard(term.clone(), &instr.exp, &case.guard)?;
                    branches.push((term_guard, self.nested(&case.block)?));
                }
                Ok(branches.into_iter().rev().fold(
                    failure(),
                    |term_else, (term_guard, term_then)| {
                        Term::If(Box::new(term_guard), Box::new(term_then), Box::new(term_else))
                    },
                ))
            }
            InstrKind::Group(instr) => self.block(&instr.block),
            // A function call is a request; any other right side is a value
            InstrKind::Let(instr) => {
                self.stats.count("tree instr: let");
                self.bind_iter(&instr.iter_instrs, &mut |ctx| match &instr.exp_r.node {
                    ExpKind::Call(name, targs, args) => {
                        let (term, is_value) = ctx.call(name, targs, args)?;
                        ctx.bind(&[&instr.exp_l], term, is_value)
                    }
                    _ => {
                        let term = ctx.exp(&instr.exp_r)?;
                        ctx.bind(&[&instr.exp_l], term, true)
                    }
                })?;
                self.block(&instr.block)
            }
            // Ask for the relation on its inputs and bind its outputs
            InstrKind::Rule(instr) => {
                self.stats.count("tree instr: relation");
                self.bind_iter(&instr.iter_instrs, &mut |ctx| {
                    let (exps_input, exps_output) = split(&instr.not_exp, &instr.input_hint);
                    let term_request = ctx.request_rel(&instr.qid, &exps_input)?;
                    ctx.bind(&exps_output, term_request, false)
                })?;
                self.block(&instr.block)
            }
            InstrKind::Result(instr) => {
                self.stats.count("tree instr: result");
                Ok(pure(tuple(self.exps(&instr.exps)?)))
            }
            InstrKind::Return(instr) => {
                self.stats.count("tree instr: return");
                Ok(pure(self.exp(&instr.exp)?))
            }
            InstrKind::Debug(instr) => self.instr(&instr.instr),
        }
    }

    /// Binds a parameter written as a pattern to the Lean parameter `name_param`.
    pub(super) fn param(&mut self, exp: &Exp, name_param: &ast::Name) -> Res<()> {
        self.bind(&[exp], Term::Name(name_param.clone()), true)
    }

    /// Translates the body of a definition after its parameters are bound.
    ///
    /// The otherwise block runs when the body produces no result.
    pub(super) fn body<'i>(
        &mut self,
        instrs: impl ExactSizeIterator<Item = &'i Instr>,
        block_else: Option<&ElseBlock>,
    ) -> Res<Term> {
        let stmts_param = std::mem::take(&mut self.stmts);
        let Some(block_else) = block_else else {
            let term = self.alternatives(instrs)?;
            let mut stmts = stmts_param;
            stmts.append(&mut self.stmts);
            return Ok(seq(stmts, term));
        };
        // The body in a scope of its own, then the otherwise block
        self.scopes.push(HashMap::new());
        let term_body = self.alternatives(instrs);
        let stmts_body = std::mem::take(&mut self.stmts);
        self.scopes.pop();
        let term_body = seq(stmts_body, term_body?);
        let term_else = self.nested(block_else)?;
        self.stats.count("tree: otherwise block");
        let term = match term_body {
            Term::OrElse(mut terms) => {
                terms.push(term_else);
                Term::OrElse(terms)
            }
            term_body => Term::OrElse(vec![term_body, term_else]),
        };
        Ok(seq(stmts_param, term))
    }
}
