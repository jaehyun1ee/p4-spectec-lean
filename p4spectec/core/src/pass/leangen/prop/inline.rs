//! Bindings of a variable written back as patterns, before printing
//!
//! AL names every input and tests its shape in premises.
//! A premise that only says what a variable is, is removed
//! and the variable replaced by what it is, everywhere in the rule:
//!
//! ```text
//! rule R/a: t ~~ t'                      rule R/a: TUPLE t_a* ~~ TUPLE t_b*
//!   -- if t matches TUPLE %                -- if |t_a*| = |t_b*|
//!   -- let TUPLE t_a* = t
//!   -- if t' matches TUPLE %
//!   -- let TUPLE t_b* = t'
//!   -- if |t_a*| = |t_b*|
//! ```
//!
//! `let pattern = x` replaces `x` by the pattern, and a test of `x`
//! against a shape without arguments (`x matches OK`, `x matches []`)
//! replaces `x` by that shape.
//! A shape test that the replaced expression passes by its form is dropped.
//! The result is read as logic and not executed, so this is no `leanprep` pass:
//! the interpreter binds inputs by the premises removed here.
//! `apply` rewrites a specification.

use crate::lang::{
    al::ast::*,
    il::ast::{ListPattern, OptPattern},
    traits::print::Print,
};

use crate::pass::leanprep::util::{make, walk};

// == Occurrences

/// The printed name of a variable, which identifies it whatever its span.
fn text(name: &Name) -> String {
    Print::to_string(name)
}

/// The names an expression mentions, bound by its own iterations or not.
fn names_exp(exp: &Exp, names: &mut Vec<String>) {
    walk::visit_exp(exp, &mut |exp| match &exp.node {
        ExpKind::Name(name) => names.push(text(name)),
        ExpKind::Iter(_, exp_iter) => {
            names.extend(exp_iter.vars.iter().map(|var| text(&var.name)));
        }
        _ => {}
    });
}

/// How a variable occurs in a piece of syntax.
#[derive(Default)]
struct Occurs {
    /// Whether the variable occurs at all, outside iterations that rebind its name.
    is_found: bool,
    /// Whether replacing the variable would change what an iteration binds:
    /// an occurrence lies under an iteration over a name in `names_avoid`,
    /// or an iteration runs over the variable itself.
    is_captured: bool,
}

/// Looks for `text_var` in an expression, under the given iteration context.
fn occurs_exp(
    exp: &Exp,
    text_var: &str,
    names_avoid: &[String],
    is_under: bool,
    occurs: &mut Occurs,
) {
    match &exp.node {
        ExpKind::Name(name) if text(name) == text_var => {
            occurs.is_found = true;
            occurs.is_captured |= is_under;
        }
        ExpKind::Iter(exp_body, exp_iter) => {
            let names: Vec<String> = exp_iter.vars.iter().map(|var| text(&var.name)).collect();
            // An iteration over the variable needs it to stay a variable
            if names.iter().any(|name| name == text_var) {
                occurs.is_found = true;
                occurs.is_captured = true;
                return;
            }
            let is_under = is_under || names.iter().any(|name| names_avoid.contains(name));
            occurs_exp(exp_body, text_var, names_avoid, is_under, occurs);
        }
        _ => walk::exp_children(exp, &mut |exp_child| {
            occurs_exp(exp_child, text_var, names_avoid, is_under, occurs);
        }),
    }
}

/// Looks for `text_var` in a premise.
fn occurs_prem(
    prem: &Prem,
    text_var: &str,
    names_avoid: &[String],
    is_under: bool,
    occurs: &mut Occurs,
) {
    match &prem.node {
        PremKind::Iter(prem_iter) => {
            let PremIter { vars_bound, vars_bind, .. } = &prem_iter.prem_iter;
            let names: Vec<String> = vars_bound
                .iter()
                .chain(vars_bind)
                .map(|var| text(&var.name))
                .collect();
            // An iteration over the variable needs it to stay a variable
            if names.iter().any(|name| name == text_var) {
                occurs.is_found = true;
                occurs.is_captured = true;
                return;
            }
            let is_under = is_under || names.iter().any(|name| names_avoid.contains(name));
            occurs_prem(&prem_iter.prem, text_var, names_avoid, is_under, occurs);
        }
        _ => walk::prem_exps(prem, &mut |exp| {
            occurs_exp(exp, text_var, names_avoid, is_under, occurs);
        }),
    }
}

// == Substitution

/// Replaces `text_var` by `exp_new` in an expression.
fn subst_exp(exp: &mut Exp, text_var: &str, exp_new: &Exp) {
    match &mut exp.node {
        ExpKind::Name(name) if text(name) == text_var => *exp = exp_new.clone(),
        ExpKind::Iter(exp_body, exp_iter) => {
            if !exp_iter.vars.iter().any(|var| text(&var.name) == text_var) {
                subst_exp(exp_body, text_var, exp_new);
            }
        }
        _ => walk::exp_children_mut(exp, &mut |exp_child| {
            subst_exp(exp_child, text_var, exp_new);
        }),
    }
}

/// Replaces `text_var` by `exp_new` in a premise.
fn subst_prem(prem: &mut Prem, text_var: &str, exp_new: &Exp) {
    match &mut prem.node {
        PremKind::Iter(prem_iter) => {
            let PremIter { vars_bound, vars_bind, .. } = &prem_iter.prem_iter;
            if !vars_bound
                .iter()
                .chain(vars_bind)
                .any(|var| text(&var.name) == text_var)
            {
                subst_prem(&mut prem_iter.prem, text_var, exp_new);
            }
        }
        _ => walk::prem_exps_mut(prem, &mut |exp| subst_exp(exp, text_var, exp_new)),
    }
}

// == Shapes

/// The shape an expression has by its form, if its form fixes one.
fn shape(exp: &Exp) -> Option<Pattern> {
    match &exp.node {
        ExpKind::Case(not_exp) => Some(Pattern::Case(not_exp.mixop().clone())),
        ExpKind::Cons(_, _) => Some(Pattern::List(ListPattern::Cons)),
        ExpKind::List(exps) if exps.is_empty() => Some(Pattern::List(ListPattern::Nil)),
        ExpKind::List(exps) => Some(Pattern::List(ListPattern::Fixed(exps.len()))),
        ExpKind::Opt(Some(_)) => Some(Pattern::Opt(OptPattern::Some)),
        ExpKind::Opt(None) => Some(Pattern::Opt(OptPattern::None)),
        _ => None,
    }
}

/// Whether two shapes are the same, whatever the spans of their atoms.
fn is_same_shape(pattern_l: &Pattern, pattern_r: &Pattern) -> bool {
    Print::to_string(pattern_l) == Print::to_string(pattern_r)
}

/// Whether a list of at least one element also has the shape `pattern`.
fn is_implied(pattern_form: &Pattern, pattern: &Pattern) -> bool {
    is_same_shape(pattern_form, pattern)
        || matches!(
            (pattern_form, pattern),
            (Pattern::List(ListPattern::Fixed(1..)), Pattern::List(ListPattern::Cons))
        )
}

/// The expression a shape without arguments stands for, at the type of `exp`.
fn exp_of_shape(exp: &Exp, pattern: &Pattern) -> Option<Exp> {
    let typ = make::typ_of(exp);
    match pattern {
        Pattern::Case(mixop) if mixop.arity() == 0 => Some(make::case(mixop, Vec::new(), &typ)),
        Pattern::List(ListPattern::Nil) => Some(make::exp(ExpKind::List(Vec::new()), &typ)),
        Pattern::Opt(OptPattern::None) => Some(make::exp(ExpKind::Opt(None), &typ)),
        _ => None,
    }
}

// == Rewrite

/// What the rewrite did, for the notes.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Bindings `let pattern = x` written back as patterns.
    pub bindings: usize,
    /// Tests `x matches shape` of a shape without arguments written back.
    pub shapes: usize,
    /// Shape tests dropped because the tested expression has the shape by form.
    pub tests: usize,
    /// Premises kept because an iteration binds the variable or the pattern's names.
    pub left: usize,
}

/// One rule as the parts a substitution reaches.
///
/// `exps_shared` and `prems_shared` belong to a rule group's match:
/// a premise of one path may not replace a variable they mention.
struct Unit<'a> {
    exps_shared: Vec<&'a mut Exp>,
    prems_shared: Option<&'a mut Vec<Prem>>,
    prems: &'a mut Vec<Prem>,
    exps: Vec<&'a mut Exp>,
}

/// The variable a premise defines and the expression that replaces it.
fn definition(prem: &Prem) -> Option<(String, Exp, bool)> {
    match &prem.node {
        // `let pattern = x`
        PremKind::Let(prem) => match &prem.exp_r.node {
            ExpKind::Name(name) => Some((text(name), prem.exp_l.clone(), true)),
            _ => None,
        },
        // `if x matches shape`, for a shape that is a value
        PremKind::If(prem) => match &prem.exp.node {
            ExpKind::Match(exp, pattern) => match &exp.node {
                ExpKind::Name(name) => {
                    exp_of_shape(exp, pattern).map(|exp_new| (text(name), exp_new, false))
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

impl Unit<'_> {
    /// How a variable occurs anywhere in the unit except the premise at `skip`.
    fn occurs(&self, text_var: &str, names_avoid: &[String], skip: (bool, usize)) -> Occurs {
        let mut occurs = Occurs::default();
        for exp in self.exps_shared.iter().chain(&self.exps) {
            occurs_exp(exp, text_var, names_avoid, false, &mut occurs);
        }
        let prems_shared = self
            .prems_shared
            .iter()
            .flat_map(|prems| prems.iter())
            .enumerate()
            .filter(|(idx, _)| skip != (true, *idx));
        let prems = self
            .prems
            .iter()
            .enumerate()
            .filter(|(idx, _)| skip != (false, *idx));
        for (_, prem) in prems_shared.chain(prems) {
            occurs_prem(prem, text_var, names_avoid, false, &mut occurs);
        }
        occurs
    }

    /// Whether the shared part mentions a variable.
    fn is_shared(&self, text_var: &str) -> bool {
        let mut occurs = Occurs::default();
        for exp in &self.exps_shared {
            occurs_exp(exp, text_var, &[], false, &mut occurs);
        }
        for prem in self.prems_shared.iter().flat_map(|prems| prems.iter()) {
            occurs_prem(prem, text_var, &[], false, &mut occurs);
        }
        occurs.is_found
    }

    /// Replaces a variable everywhere in the unit.
    fn subst(&mut self, text_var: &str, exp_new: &Exp) {
        for exp in self.exps_shared.iter_mut().chain(&mut self.exps) {
            subst_exp(exp, text_var, exp_new);
        }
        let prems_shared = self
            .prems_shared
            .iter_mut()
            .flat_map(|prems| prems.iter_mut());
        for prem in prems_shared.chain(self.prems.iter_mut()) {
            subst_prem(prem, text_var, exp_new);
        }
    }

    /// Writes one defining premise back, if any can be; returns whether one was.
    ///
    /// With `is_own` the unit's own premises are tried, otherwise the shared ones.
    fn step(&mut self, is_own: bool, stats: &mut Stats) -> bool {
        let count = if is_own {
            self.prems.len()
        } else {
            self.prems_shared.as_ref().map_or(0, |prems| prems.len())
        };
        for idx in 0..count {
            let prem = if is_own {
                &self.prems[idx]
            } else {
                &self.prems_shared.as_ref().expect("counted above")[idx]
            };
            let Some((text_var, exp_new, is_binding)) = definition(prem) else { continue };
            // The replacement must not mention the variable it replaces
            let mut names_new = Vec::new();
            names_exp(&exp_new, &mut names_new);
            if names_new.contains(&text_var) {
                continue;
            }
            // A path's premise may not change what the whole group shares
            if is_own && self.is_shared(&text_var) {
                continue;
            }
            let occurs = self.occurs(&text_var, &names_new, (!is_own, idx));
            if occurs.is_captured {
                continue;
            }
            if is_own {
                self.prems.remove(idx);
            } else {
                self.prems_shared
                    .as_mut()
                    .expect("counted above")
                    .remove(idx);
            }
            self.subst(&text_var, &exp_new);
            if is_binding {
                stats.bindings += 1;
            } else {
                stats.shapes += 1;
            }
            return true;
        }
        false
    }
}

/// Counts the defining premises that stayed.
fn count_left(prems: &[Prem], stats: &mut Stats) {
    stats.left += prems
        .iter()
        .filter(|prem| definition(prem).is_some())
        .count();
}

/// Drops the shape tests that an expression passes by its form.
fn drop_tests(prems: &mut Vec<Prem>, stats: &mut Stats) {
    prems.retain(|prem| {
        let PremKind::If(prem) = &prem.node else { return true };
        let ExpKind::Match(exp, pattern) = &prem.exp.node else { return true };
        let is_passed = shape(exp).is_some_and(|pattern_form| is_implied(&pattern_form, pattern));
        if is_passed {
            stats.tests += 1;
        }
        !is_passed
    });
}

/// Writes the defining premises of a clause or row back.
fn inline_clause(args: &mut [Arg], prems: &mut Vec<Prem>, ret: &mut Exp, stats: &mut Stats) {
    let mut exps: Vec<&mut Exp> = args
        .iter_mut()
        .filter_map(|arg| match &mut arg.node {
            ArgKind::Exp(exp) => Some(&mut **exp),
            ArgKind::Def(_) => None,
        })
        .collect();
    exps.push(ret);
    let mut unit = Unit { exps_shared: Vec::new(), prems_shared: None, prems, exps };
    while unit.step(true, stats) {}
    drop_tests(prems, stats);
    count_left(prems, stats);
}

/// Writes the defining premises of a rule group back.
fn inline_group(rule_match: &mut RuleMatch, rule_paths: &mut [RulePath], stats: &mut Stats) {
    // The match's own premises reach the match and every path
    loop {
        // Gather the paths' premises so the substitution reaches them
        let counts: Vec<usize> = rule_paths
            .iter()
            .map(|rule_path| rule_path.prems.len())
            .collect();
        let mut prems_all: Vec<Prem> = Vec::new();
        for rule_path in rule_paths.iter_mut() {
            prems_all.append(&mut rule_path.prems);
        }
        let mut exps: Vec<&mut Exp> = rule_match.exps_input.iter_mut().collect();
        for rule_path in rule_paths.iter_mut() {
            exps.extend(rule_path.res.iter_mut());
        }
        let mut prems_match = std::mem::take(&mut rule_match.prems);
        let is_changed = {
            let mut unit = Unit {
                exps_shared: Vec::new(),
                prems_shared: Some(&mut prems_all),
                prems: &mut prems_match,
                exps,
            };
            unit.step(true, stats)
        };
        rule_match.prems = prems_match;
        // Hand the paths' premises back
        let mut prems_all = prems_all.into_iter();
        for (rule_path, count) in rule_paths.iter_mut().zip(counts) {
            rule_path.prems = prems_all.by_ref().take(count).collect();
        }
        if !is_changed {
            break;
        }
    }
    // A path's own premises reach that path alone
    for rule_path in rule_paths.iter_mut() {
        let mut unit = Unit {
            exps_shared: rule_match.exps_input.iter_mut().collect(),
            prems_shared: Some(&mut rule_match.prems),
            prems: &mut rule_path.prems,
            exps: rule_path.res.iter_mut().collect(),
        };
        while unit.step(true, stats) {}
        drop_tests(&mut rule_path.prems, stats);
        count_left(&rule_path.prems, stats);
    }
    drop_tests(&mut rule_match.prems, stats);
    count_left(&rule_match.prems, stats);
    // The signature is the inputs as written
    rule_match.exps_signature = rule_match.exps_input.clone();
}

/// Writes bindings of variables back as patterns, throughout a specification.
pub fn apply(mut spec: Spec) -> (Spec, Stats) {
    let mut stats = Stats::default();
    for def in spec.iter_mut().flat_map(|module| &mut module.defs) {
        match &mut def.node {
            DefKind::Rel(RelDef::Defined(rel)) => {
                for group in &mut rel.rule_groups {
                    let group = &mut group.node;
                    inline_group(&mut group.rule_match, &mut group.rule_paths, &mut stats);
                }
                if let Some(group) = &mut rel.else_group {
                    let group = &mut group.node;
                    inline_group(
                        &mut group.rule_match,
                        std::slice::from_mut(&mut group.rule_path),
                        &mut stats,
                    );
                }
            }
            DefKind::MetaFunc(MetaFuncDef::Defined(func)) => {
                for clause in &mut func.clauses {
                    let clause = &mut clause.node;
                    inline_clause(&mut clause.args, &mut clause.prems, &mut clause.ret, &mut stats);
                }
                if let Some(clause) = &mut func.else_clause {
                    let clause = &mut clause.node.clause;
                    inline_clause(&mut clause.args, &mut clause.prems, &mut clause.ret, &mut stats);
                }
            }
            DefKind::MetaFunc(MetaFuncDef::Table(func)) => {
                for row in &mut func.table_rows {
                    let row = &mut row.node;
                    inline_clause(&mut row.args, &mut row.prems, &mut row.ret, &mut stats);
                }
            }
            _ => {}
        }
    }
    (spec, stats)
}
