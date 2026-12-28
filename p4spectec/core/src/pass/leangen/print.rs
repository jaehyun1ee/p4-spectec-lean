//! Lean source text for the syntax tree of `ast`
//!
//! This is the one place a name becomes Lean text.
//! `ident` keeps letters, digits, `_`, and `'`, spells any other character
//! as a word, and appends `_` to a Lean keyword;
//! `name` joins the segments of a name with dots.
//! `file` prints a whole file with its imports and options;
//! terms are parenthesized wherever they are not at the top of a position.
//!
//! ```text
//! Seg("not-equal")           not_equal
//! Seg("% -> % : %", 1)       x_pct_minus_gt_pct_colon_pct_1
//! [Test, type, TUPLE]        Test.type.TUPLE
//! ```

use std::fmt::Write;

use super::ast::*;

// == Identifiers

/// Words Lean reserves, which no generated identifier may be.
const KEYWORDS: &[&str] = &[
    "abbrev",
    "at",
    "attribute",
    "axiom",
    "by",
    "calc",
    "catch",
    "class",
    "deriving",
    "do",
    "else",
    "end",
    "example",
    "exists",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "instance",
    "let",
    "local",
    "macro",
    "match",
    "mut",
    "mutual",
    "namespace",
    "nomatch",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "return",
    "section",
    "set_option",
    "show",
    "structure",
    "syntax",
    "termination_by",
    "then",
    "theorem",
    "try",
    "universe",
    "unless",
    "unsafe",
    "using",
    "variable",
    "where",
    "with",
    "Type",
    "Prop",
    "Sort",
];

/// Names Lean generates under an inductive type, which no member may take.
const MEMBERS: &[&str] = &[
    "rec",
    "recOn",
    "casesOn",
    "noConfusion",
    "noConfusionType",
    "below",
    "brecOn",
    "ibelow",
    "binductionOn",
    "sizeOf",
    "inj",
    "injEq",
    "ctorIdx",
    "toCtorIdx",
    "ctorElim",
    "ndrec",
    "mk",
];

/// Root names of the Lean library, which no specification module may take.
pub const ROOTS: &[&str] = &[
    "List",
    "Option",
    "Nat",
    "Int",
    "Bool",
    "String",
    "Unit",
    "Prod",
    "Classical",
    "SpecTec",
    "some",
    "none",
    "true",
    "false",
    "True",
    "False",
    "Eq",
    "And",
    "Or",
    "Not",
    "Exists",
    "Char",
    "Array",
    "Function",
    "Fin",
    "Sum",
    "Id",
    "Lean",
    "Std",
    "Decidable",
    "Subtype",
    "Monad",
    "OptionT",
    "Type",
    "Prop",
    "pure",
    "failure",
];

/// The word that spells a character no Lean identifier can hold.
fn word(character: char) -> &'static str {
    match character {
        '+' => "plus",
        '-' => "minus",
        '*' => "star",
        '/' => "slash",
        '\\' => "bslash",
        '<' => "lt",
        '>' => "gt",
        '=' => "eq",
        ':' => "colon",
        ';' => "semi",
        '.' => "dot",
        ',' => "comma",
        '|' => "bar",
        '&' => "amp",
        '!' => "bang",
        '~' => "tilde",
        '^' => "caret",
        '%' => "pct",
        '#' => "hash",
        '@' => "at",
        '?' => "q",
        '$' => "dollar",
        '(' => "lparen",
        ')' => "rparen",
        '[' => "lbrack",
        ']' => "rbrack",
        '{' => "lbrace",
        '}' => "rbrace",
        _ => "x",
    }
}

/// Spells specification text as a Lean identifier of the given kind.
///
/// `not-equal` becomes `not_equal`, `end` becomes `end_`,
/// and a constructor `mk` becomes `mk_`.
pub fn ident(kind: NameKind, text: &str) -> String {
    if kind == NameKind::Lib {
        return String::from(text);
    }
    let mut lean = String::new();
    let mut is_spelled = false;
    for character in text.chars() {
        // Keep identifier characters, spell symbols, and separate both by `_`
        if character.is_ascii_alphanumeric() || character == '_' || character == '\'' {
            if is_spelled && character != '_' {
                lean.push('_');
            }
            lean.push(character);
            is_spelled = false;
        } else if character == '-' || character.is_whitespace() {
            lean.push('_');
            is_spelled = false;
        } else {
            if !lean.is_empty() && !lean.ends_with('_') {
                lean.push('_');
            }
            lean.push_str(word(character));
            is_spelled = true;
        }
    }
    // An identifier starts with a letter and is no keyword
    let starts_badly = lean
        .chars()
        .next()
        .is_none_or(|character| !character.is_ascii_alphabetic());
    if starts_badly {
        lean.insert(0, 'x');
    }
    let is_member = matches!(kind, NameKind::Ctor | NameKind::Field);
    if KEYWORDS.contains(&lean.as_str()) || (is_member && MEMBERS.contains(&lean.as_str())) {
        lean.push('_');
    }
    lean
}

/// Spells one segment: its identifier and then its disambiguator.
fn seg(kind: NameKind, seg: &Seg) -> String {
    let mut lean = ident(kind, &seg.text);
    if seg.index > 0 {
        write!(lean, "_{}", seg.index).expect("writing to a string cannot fail");
    }
    lean
}

/// Spells a specification module as a namespace, apart from the library roots.
pub fn root(text: &str) -> String {
    let mut lean = ident(NameKind::Typ, text);
    if ROOTS.contains(&lean.as_str()) {
        lean.push('_');
    }
    lean
}

/// Spells a name in full: `Test.type.TUPLE`.
pub fn name(name: &Name) -> String {
    let count = name.path.len();
    let mut leans = Vec::with_capacity(count);
    for (idx, seg_name) in name.path.iter().enumerate() {
        // Only the base is a member; the segments before it are namespaces
        let is_base = idx + 1 == count || name.kind == NameKind::Lib;
        let kind = if is_base { name.kind } else { NameKind::Typ };
        // Keep a specification module apart from a library root of the same name
        if idx == 0 && count > 1 && name.kind != NameKind::Lib {
            leans.push(root(&seg_name.text));
        } else {
            leans.push(seg(kind, seg_name));
        }
    }
    leans.join(".")
}

/// Spells a module path: `Spec.Typ.Test`.
pub fn mod_path(path: &ModPath) -> String {
    path.0.join(".")
}

// == Terms

/// A Lean string literal.
fn text(text: &str) -> String {
    let mut lean = String::from("\"");
    for character in text.chars() {
        match character {
            '"' => lean.push_str("\\\""),
            '\\' => lean.push_str("\\\\"),
            '\n' => lean.push_str("\\n"),
            '\t' => lean.push_str("\\t"),
            '\r' => lean.push_str("\\r"),
            character => lean.push(character),
        }
    }
    lean.push('"');
    lean
}

/// The symbol of an infix operator.
fn op(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::Div => "/",
        Op::Mod => "%",
        Op::Pow => "^",
        Op::Lt => "<",
        Op::Le => "≤",
        Op::Gt => ">",
        Op::Ge => "≥",
        Op::Eq => "=",
        Op::Ne => "≠",
        Op::BEq => "==",
        Op::BNe => "!=",
        Op::And => "∧",
        Op::Or => "∨",
        Op::Iff => "↔",
        Op::BAnd => "&&",
        Op::BOr => "||",
        Op::Cons => "::",
        Op::Append => "++",
        Op::Mem => "∈",
        Op::Prod => "×",
    }
}

/// A binder in its brackets.
fn binder(binder: &Binder, indent: usize) -> String {
    let lean_typ = term(&binder.typ, indent);
    match binder.kind {
        BinderKind::Explicit => format!("({} : {lean_typ})", name(&binder.name)),
        BinderKind::Implicit => format!("{{{} : {lean_typ}}}", name(&binder.name)),
        BinderKind::Instance => format!("[{lean_typ}]"),
    }
}

/// Binders separated by spaces.
fn binders(binders: &[Binder], indent: usize) -> String {
    binders
        .iter()
        .map(|binder_one| binder(binder_one, indent))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The spaces of an indentation.
fn pad(indent: usize) -> String {
    " ".repeat(indent)
}

/// How tightly an operator binds, and to which side it associates.
///
/// The numbers are Lean's own, so that a term printed without
/// parentheses parses back to the same tree.
fn fixity(op: Op) -> (u8, Assoc) {
    match op {
        Op::Pow => (75, Assoc::Right),
        Op::Mul | Op::Div | Op::Mod => (70, Assoc::Left),
        Op::Cons => (67, Assoc::Right),
        Op::Add | Op::Sub | Op::Append => (65, Assoc::Left),
        Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne | Op::BEq | Op::BNe | Op::Mem => {
            (50, Assoc::None)
        }
        Op::And | Op::Prod => (35, Assoc::Right),
        Op::BAnd => (35, Assoc::Left),
        Op::Or => (30, Assoc::Right),
        Op::BOr => (30, Assoc::Left),
        Op::Iff => (20, Assoc::None),
    }
}

/// The side on which an operator of equal precedence needs no parentheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
    None,
}

/// The precedence of an application.
const PREC_APP: u8 = 90;
/// The precedence of an argument, which only an atomic term has.
const PREC_ARG: u8 = 100;
/// The precedence of `→`.
const PREC_ARROW: u8 = 25;
/// The precedence of `<|>`.
const PREC_ORELSE: u8 = 20;

/// The precedence a term prints at.
fn prec(term: &Term) -> u8 {
    match term {
        Term::Name(_)
        | Term::Sort(Sort::Prop | Sort::Type)
        | Term::Nat(_)
        | Term::Int(_)
        | Term::Str(_)
        | Term::Wild
        | Term::List(_)
        | Term::Index(..)
        | Term::Ascribe(..) => PREC_ARG,
        Term::Tuple(terms) => match terms.as_slice() {
            [term_one] => prec(term_one),
            _ => PREC_ARG,
        },
        Term::Sort(Sort::Type1 | Sort::TypeAny) | Term::App(..) => PREC_APP,
        Term::Neg(_) | Term::BNot(_) => 75,
        Term::Infix(op_term, ..) => fixity(*op_term).0,
        Term::Matches(..) => 50,
        Term::Not(_) => 40,
        Term::Arrow(..) => PREC_ARROW,
        Term::OrElse(_) => PREC_ORELSE,
        Term::Forall(..)
        | Term::Exists(..)
        | Term::Lam(..)
        | Term::Match(..)
        | Term::Do(_)
        | Term::If(..) => 0,
    }
}

/// Prints a term where one of at least the given precedence is expected.
fn sub(term_sub: &Term, prec_min: u8, indent: usize) -> String {
    let lean = term(term_sub, indent);
    if prec(term_sub) >= prec_min { lean } else { format!("({lean})") }
}

/// Prints a term as an argument: in parentheses unless it is atomic.
fn atom(term_arg: &Term, indent: usize) -> String {
    sub(term_arg, PREC_ARG, indent)
}

/// Prints the statements of a `do` block, one per line at `indent`.
fn stmts(stmts: &[Stmt], indent: usize) -> String {
    let mut lean = String::new();
    for stmt in stmts {
        lean.push_str(&pad(indent));
        match stmt {
            // A constructor pattern in parentheses: `let C a := e` would define `C`
            Stmt::Bind(pat, term_bound) => {
                lean.push_str(&format!(
                    "let {} ← {}",
                    atom(pat, indent + 2),
                    term(term_bound, indent + 2)
                ));
            }
            Stmt::Let(pat, term_bound) => {
                lean.push_str(&format!(
                    "let {} := {}",
                    atom(pat, indent + 2),
                    term(term_bound, indent + 2)
                ));
            }
            Stmt::BindOr(pat, term_bound, term_else) => {
                lean.push_str(&format!(
                    "let {} ← {} | {}",
                    term(pat, indent + 2),
                    term(term_bound, indent + 2),
                    term(term_else, indent + 2)
                ));
            }
            Stmt::LetOr(pat, term_bound, term_else) => {
                lean.push_str(&format!(
                    "let {} := {} | {}",
                    term(pat, indent + 2),
                    term(term_bound, indent + 2),
                    term(term_else, indent + 2)
                ));
            }
            Stmt::Term(term_run) => lean.push_str(&term(term_run, indent + 2)),
        }
        lean.push('\n');
    }
    lean.pop();
    lean
}

/// Prints a term at the top of a position, without outer parentheses.
///
/// A term that spans lines puts its inner lines at `indent` or deeper.
pub fn term(term_top: &Term, indent: usize) -> String {
    match term_top {
        Term::Name(name_term) => name(name_term),
        Term::Sort(Sort::Prop) => String::from("Prop"),
        Term::Sort(Sort::Type) => String::from("Type"),
        Term::Sort(Sort::Type1) => String::from("Type 1"),
        Term::Sort(Sort::TypeAny) => String::from("Type _"),
        Term::Nat(digits) => digits.clone(),
        Term::Int(digits) => format!("({digits} : Int)"),
        Term::Str(value) => text(value),
        Term::Wild => String::from("_"),
        Term::App(head, args) => {
            let mut lean = atom(head, indent);
            for arg in args {
                lean.push(' ');
                lean.push_str(&atom(arg, indent));
            }
            lean
        }
        // An arrow associates to the right
        Term::Arrow(typ_param, typ_ret) => format!(
            "{} → {}",
            sub(typ_param, PREC_ARROW + 1, indent),
            sub(typ_ret, PREC_ARROW, indent)
        ),
        Term::Forall(binders_term, body) => {
            format!("∀ {}, {}", binders(binders_term, indent), term(body, indent))
        }
        Term::Exists(binders_term, body) => {
            format!("∃ {}, {}", binders(binders_term, indent), term(body, indent))
        }
        Term::Lam(params, body) => {
            let leans: Vec<String> = params
                .iter()
                .map(|(pat, typ)| match typ {
                    Term::Wild => atom(pat, indent),
                    typ => format!("({} : {})", term(pat, indent), term(typ, indent)),
                })
                .collect();
            format!("fun {} => {}", leans.join(" "), term(body, indent))
        }
        Term::Not(term_inner) => format!("¬ {}", sub(term_inner, 40, indent)),
        Term::BNot(term_inner) => format!("!{}", atom(term_inner, indent)),
        Term::Neg(term_inner) => format!("-{}", sub(term_inner, 75, indent)),
        Term::Infix(op_term, term_l, term_r) => {
            let (prec_op, assoc) = fixity(*op_term);
            let prec_l = if assoc == Assoc::Left { prec_op } else { prec_op + 1 };
            let prec_r = if assoc == Assoc::Right { prec_op } else { prec_op + 1 };
            format!(
                "{} {} {}",
                sub(term_l, prec_l, indent),
                op(*op_term),
                sub(term_r, prec_r, indent)
            )
        }
        Term::Matches(term_tested, pat) => {
            format!("{} matches {}", sub(term_tested, 51, indent), sub(pat, 51, indent))
        }
        Term::Tuple(terms) => match terms.as_slice() {
            [] => String::from("()"),
            [term_one] => term(term_one, indent),
            terms => {
                let leans: Vec<String> = terms
                    .iter()
                    .map(|term_one| term(term_one, indent))
                    .collect();
                format!("({})", leans.join(", "))
            }
        },
        Term::List(terms) => {
            let leans: Vec<String> = terms
                .iter()
                .map(|term_one| term(term_one, indent))
                .collect();
            format!("[{}]", leans.join(", "))
        }
        Term::Ascribe(term_inner, typ) => {
            format!("({} : {})", term(term_inner, indent), term(typ, indent))
        }
        Term::Index(term_base, term_idx) => {
            format!("{}[{}]?", atom(term_base, indent), term(term_idx, indent))
        }
        Term::Match(terms, arms) => {
            let leans: Vec<String> = terms
                .iter()
                .map(|term_one| term(term_one, indent))
                .collect();
            let mut lean = format!("match {} with", leans.join(", "));
            for arm in arms {
                let leans_pat: Vec<String> = arm.pats.iter().map(|pat| term(pat, indent)).collect();
                lean.push_str(&format!(
                    "\n{}| {} =>\n{}{}",
                    pad(indent),
                    leans_pat.join(", "),
                    pad(indent + 4),
                    term(&arm.body, indent + 4)
                ));
            }
            lean
        }
        Term::Do(stmts_do) => format!("do\n{}", stmts(stmts_do, indent)),
        Term::OrElse(terms) => {
            let leans: Vec<String> = terms
                .iter()
                .map(|term_one| sub(term_one, PREC_ORELSE + 1, indent + 4))
                .collect();
            leans.join(&format!("\n{}<|> ", pad(indent + 2)))
        }
        Term::If(term_cond, term_then, term_else) => format!(
            "if {} then\n{}{}\n{}else\n{}{}",
            sub(term_cond, 1, indent + 4),
            pad(indent + 2),
            term(term_then, indent + 2),
            pad(indent),
            pad(indent + 2),
            term(term_else, indent + 2)
        ),
    }
}

// == Declarations

/// Prints a comment above a declaration at the given indentation.
fn doc(doc: &Option<String>, indent: usize) -> String {
    let Some(doc) = doc else { return String::new() };
    let pad = pad(indent);
    doc.lines()
        .map(|line| format!("{pad}-- {line}\n"))
        .collect()
}

/// Prints the classes an inductive or structure derives.
fn derives(derives: &[Name]) -> String {
    if derives.is_empty() {
        return String::new();
    }
    let leans: Vec<String> = derives.iter().map(name).collect();
    format!("  deriving {}\n", leans.join(", "))
}

/// Prints the parameters of a declaration, with the space before them.
fn params(params: &[Binder]) -> String {
    if params.is_empty() { String::new() } else { format!(" {}", binders(params, 4)) }
}

/// Prints one declaration.
pub fn decl(decl_top: &Decl) -> String {
    let mut lean = doc(&decl_top.doc, 0);
    match &decl_top.kind {
        DeclKind::Inductive(inductive) => {
            lean.push_str(&format!(
                "inductive {}{} : {} where\n",
                name(&inductive.name),
                params(&inductive.params),
                term(&inductive.typ, 4)
            ));
            for ctor_one in &inductive.ctors {
                lean.push_str(&doc(&ctor_one.doc, 2));
                let base = ctor_one.name.path.last().expect("a name has a base");
                lean.push_str(&format!("  | {}", seg(NameKind::Ctor, base)));
                // Put the variables on one line and each hypothesis on its own
                let (binders_var, binders_hyp): (Vec<&Binder>, Vec<&Binder>) = ctor_one
                    .binders
                    .iter()
                    .partition(|binder_one| binder_one.kind == BinderKind::Implicit);
                if !binders_var.is_empty() {
                    let leans: Vec<String> = binders_var
                        .iter()
                        .map(|binder_one| binder(binder_one, 8))
                        .collect();
                    lean.push_str(&format!("\n      {}", leans.join(" ")));
                }
                for binder_one in &binders_hyp {
                    lean.push_str(&format!("\n      {}", binder(binder_one, 8)));
                }
                if ctor_one.binders.is_empty() {
                    lean.push_str(&format!(" : {}\n", term(&ctor_one.typ, 8)));
                } else {
                    lean.push_str(&format!("\n      : {}\n", term(&ctor_one.typ, 8)));
                }
            }
            lean.push_str(&derives(&inductive.derives));
        }
        DeclKind::Structure(structure) => {
            lean.push_str(&format!(
                "structure {}{} : Type where\n",
                name(&structure.name),
                params(&structure.params)
            ));
            let base = structure.ctor.path.last().expect("a name has a base");
            lean.push_str(&format!("  {} ::\n", seg(NameKind::Ctor, base)));
            for (name_field, typ) in &structure.fields {
                let base = name_field.path.last().expect("a name has a base");
                lean.push_str(&format!("  {} : {}\n", seg(NameKind::Field, base), term(typ, 4)));
            }
            lean.push_str(&derives(&structure.derives));
        }
        DeclKind::Def(def) => {
            let keyword = match def.keyword {
                DefKeyword::Def => "def",
                DefKeyword::Abbrev => "abbrev",
                DefKeyword::Theorem => "theorem",
                DefKeyword::Instance => "instance",
            };
            if def.is_noncomputable {
                lean.push_str("noncomputable ");
            }
            let lean_name = match def.keyword {
                DefKeyword::Instance => String::new(),
                _ => format!(" {}", name(&def.name)),
            };
            lean.push_str(&format!(
                "{keyword}{lean_name}{} : {} :=\n  {}\n",
                params(&def.params),
                term(&def.typ, 4),
                term(&def.body, 2)
            ));
        }
        DeclKind::Axiom(constant) => {
            lean.push_str(&format!(
                "axiom {} : {}\n",
                name(&constant.name),
                term(&constant.typ, 4)
            ));
        }
        DeclKind::Opaque(constant) => {
            lean.push_str(&format!(
                "opaque {} : {}\n",
                name(&constant.name),
                term(&constant.typ, 4)
            ));
        }
        DeclKind::Mutual(decls) => {
            lean.push_str("mutual\n\n");
            for decl_inner in decls {
                lean.push_str(&decl(decl_inner));
                lean.push('\n');
            }
            lean.push_str("end\n");
        }
        DeclKind::Variable(binders_decl) => {
            lean.push_str(&format!("variable {}\n", binders(binders_decl, 4)));
        }
    }
    lean
}

// == Files

/// The options every generated file sets.
///
/// Without unlimited heartbeats a large `mutual` block times out,
/// and the generated lemmas cost time no proof here needs.
const OPTIONS: &str = "\
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
";

/// Prints a whole file: imports, options, then the declarations.
pub fn file(file: &File) -> String {
    let mut lean = String::new();
    for import in file.imports() {
        lean.push_str(&format!("import {}\n", mod_path(&import)));
    }
    lean.push_str(&format!("\n/-\n{}\n-/\n\n", file.doc.trim_end()));
    lean.push_str(OPTIONS);
    for (option, value) in &file.options {
        lean.push_str(&format!("set_option {option} {value}\n"));
    }
    for decl_one in &file.decls {
        lean.push('\n');
        lean.push_str(&decl(decl_one));
    }
    lean
}
