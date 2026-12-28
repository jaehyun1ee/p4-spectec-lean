//! A small Lean 4 syntax tree, as much as the generator emits
//!
//! The generator builds `File`s of `Decl`s over `Term`s and never text:
//! strings appear only as the base text of a name segment and in literals.
//! A `Name` keeps the specification's spelling and the file that declares it,
//! so `print` alone decides how a name is spelled in Lean,
//! and the imports of a file are the modules of the names it mentions.
//!
//! ```text
//! Name { module: Spec.Rel.Test, kind: Rel, path: [Test, Cast_neq] }
//!   prints as `Test.Cast_neq` and makes its users import `Spec.Rel.Test`
//! ```

use std::rc::Rc;

// == Names

/// The path of a Lean module, `Spec.Typ.Test`; empty for what needs no import.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ModPath(pub Vec<Rc<str>>);

impl ModPath {
    /// The module at the given dot-separated path.
    pub fn new(path: &str) -> Self {
        ModPath(path.split('.').map(Rc::from).collect())
    }

    /// Tells whether this is the empty path, which no file has.
    pub fn is_none(&self) -> bool {
        self.0.is_empty()
    }

    /// The module one segment below this one.
    pub fn child(&self, text: &str) -> Self {
        let mut path = self.0.clone();
        path.push(Rc::from(text));
        ModPath(path)
    }
}

/// What a name stands for, which decides how the printer spells it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum NameKind {
    /// A type of the specification.
    Typ,
    /// A constructor of a type, or of an inductive proposition.
    Ctor,
    /// A field of a structure.
    Field,
    /// A relation or function as an inductive proposition.
    Rel,
    /// A Lean function: a builtin, an extern, or an interaction-tree body.
    Func,
    /// A variable bound inside one declaration.
    Var,
    /// A name of Lean itself or of the fixed support files, spelled as it is.
    Lib,
}

/// One dot-separated part of a name: specification text and a disambiguator.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Seg {
    pub text: Rc<str>,
    /// Zero, or the suffix that keeps two names with one spelling apart.
    pub index: u32,
}

impl Seg {
    /// A segment with no disambiguator.
    pub fn new(text: &str) -> Self {
        Seg { text: Rc::from(text), index: 0 }
    }
}

/// A Lean name, kept as structure until it is printed.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Name {
    /// The file that declares the name; empty for a variable or a Lean name.
    pub module: ModPath,
    pub kind: NameKind,
    /// The namespaces and then the base, outermost first.
    pub path: Vec<Seg>,
}

impl Name {
    /// A variable, local to one declaration.
    pub fn var(seg: Seg) -> Self {
        Name { module: ModPath::default(), kind: NameKind::Var, path: vec![seg] }
    }

    /// A name of Lean's own library, such as `List.map`.
    pub fn lib(path: &str) -> Self {
        Name {
            module: ModPath::default(),
            kind: NameKind::Lib,
            path: path.split('.').map(Seg::new).collect(),
        }
    }

    /// A name declared by one of the fixed support files.
    pub fn support(module: &str, path: &str) -> Self {
        Name { module: ModPath::new(module), ..Name::lib(path) }
    }

    /// The name one segment below this one, of the given kind.
    pub fn member(&self, kind: NameKind, seg: Seg) -> Self {
        let mut path = self.path.clone();
        path.push(seg);
        Name { module: self.module.clone(), kind, path }
    }

    /// The declaration that owns the name: a constructor or field belongs to its type.
    pub fn owner(&self) -> &[Seg] {
        match self.kind {
            NameKind::Ctor | NameKind::Field => &self.path[..self.path.len() - 1],
            _ => &self.path,
        }
    }

    /// Tells whether a declaration of a generated file carries the name.
    pub fn is_global(&self) -> bool {
        !matches!(self.kind, NameKind::Var | NameKind::Lib)
    }
}

// == Terms

/// A universe of types or propositions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Prop,
    Type,
    /// `Type 1`, for a type that holds types.
    Type1,
    /// `Type _`, a type at a level the declaration leaves open.
    TypeAny,
}

/// An infix operator of the generated terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    /// Boolean equality `==`, for a computed test.
    BEq,
    /// Boolean inequality `!=`.
    BNe,
    And,
    Or,
    Iff,
    /// Boolean conjunction `&&`.
    BAnd,
    /// Boolean disjunction `||`.
    BOr,
    Cons,
    Append,
    Mem,
    Prod,
}

/// How a binder is bracketed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderKind {
    /// `(x : T)`
    Explicit,
    /// `{x : T}`
    Implicit,
    /// `[Monad m]`, with the name unused.
    Instance,
}

/// A bound variable with its type.
#[derive(Clone, Debug, PartialEq)]
pub struct Binder {
    pub name: Name,
    pub typ: Term,
    pub kind: BinderKind,
}

impl Binder {
    /// An explicit binder `(name : typ)`.
    pub fn explicit(name: Name, typ: Term) -> Self {
        Binder { name, typ, kind: BinderKind::Explicit }
    }

    /// An implicit binder `{name : typ}`.
    pub fn implicit(name: Name, typ: Term) -> Self {
        Binder { name, typ, kind: BinderKind::Implicit }
    }
}

/// One arm of a `match`: a pattern per scrutinee and the body.
#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pats: Vec<Term>,
    pub body: Term,
}

/// One statement of a `do` block.
#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    /// `let pat ← term`
    Bind(Term, Term),
    /// `let pat := term`
    Let(Term, Term),
    /// `let pat ← term | alternative`, for a pattern that may not match.
    BindOr(Term, Term, Term),
    /// `let pat := term | alternative`, for a pattern that may not match.
    LetOr(Term, Term, Term),
    /// A term run for its effect, or the result when it comes last.
    Term(Term),
}

/// A Lean term, type, proposition, or pattern.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Name(Name),
    Sort(Sort),
    /// A natural number literal, in decimal.
    Nat(String),
    /// An integer literal, in decimal with an optional sign.
    Int(String),
    /// A string literal, unescaped.
    Str(String),
    /// The wildcard `_`, in a pattern or for an inferred argument.
    Wild,
    App(Box<Term>, Vec<Term>),
    /// `A → B`, a function type or an implication.
    Arrow(Box<Term>, Box<Term>),
    Forall(Vec<Binder>, Box<Term>),
    Exists(Vec<Binder>, Box<Term>),
    /// `fun pat … => body`, each pattern with its type.
    Lam(Vec<(Term, Term)>, Box<Term>),
    Not(Box<Term>),
    /// Boolean negation `!b`.
    BNot(Box<Term>),
    /// Arithmetic negation `-x`.
    Neg(Box<Term>),
    Infix(Op, Box<Term>, Box<Term>),
    /// `()` for none, the term itself for one, an anonymous tuple otherwise.
    Tuple(Vec<Term>),
    List(Vec<Term>),
    /// `(term : typ)`
    Ascribe(Box<Term>, Box<Term>),
    /// `base[idx]?`
    Index(Box<Term>, Box<Term>),
    Match(Vec<Term>, Vec<Arm>),
    /// `term matches pat`, the boolean test of a shape.
    Matches(Box<Term>, Box<Term>),
    Do(Vec<Stmt>),
    /// `a <|> b <|> …`
    OrElse(Vec<Term>),
    If(Box<Term>, Box<Term>, Box<Term>),
}

impl Term {
    /// A reference to a Lean library name.
    pub fn lib(path: &str) -> Term {
        Term::Name(Name::lib(path))
    }

    /// An application, or the head alone when there are no arguments.
    pub fn app(head: Term, args: Vec<Term>) -> Term {
        if args.is_empty() { head } else { Term::App(Box::new(head), args) }
    }

    /// An application of a Lean library name.
    pub fn app_lib(path: &str, args: Vec<Term>) -> Term {
        Term::app(Term::lib(path), args)
    }

    /// An infix operation.
    pub fn infix(op: Op, term_l: Term, term_r: Term) -> Term {
        Term::Infix(op, Box::new(term_l), Box::new(term_r))
    }

    /// The function type from each of `typs` to `typ_end`.
    pub fn arrows(typs: Vec<Term>, typ_end: Term) -> Term {
        typs.into_iter()
            .rev()
            .fold(typ_end, |typ, typ_param| Term::Arrow(Box::new(typ_param), Box::new(typ)))
    }

    /// The conjunction of the terms, `True` when there are none.
    pub fn and(terms: Vec<Term>) -> Term {
        terms
            .into_iter()
            .rev()
            .reduce(|term_r, term_l| Term::infix(Op::And, term_l, term_r))
            .unwrap_or_else(|| Term::lib("True"))
    }

    /// Visits the term and every term inside it, outermost first.
    pub fn visit<'a>(&'a self, visit: &mut dyn FnMut(&'a Term)) {
        visit(self);
        let binders = |binders: &'a [Binder], visit: &mut dyn FnMut(&'a Term)| {
            binders.iter().for_each(|binder| binder.typ.visit(visit));
        };
        match self {
            Term::Name(_)
            | Term::Sort(_)
            | Term::Nat(_)
            | Term::Int(_)
            | Term::Str(_)
            | Term::Wild => {}
            Term::App(head, args) => {
                head.visit(visit);
                args.iter().for_each(|arg| arg.visit(visit));
            }
            Term::Arrow(term_l, term_r)
            | Term::Infix(_, term_l, term_r)
            | Term::Ascribe(term_l, term_r)
            | Term::Matches(term_l, term_r)
            | Term::Index(term_l, term_r) => {
                term_l.visit(visit);
                term_r.visit(visit);
            }
            Term::Forall(binders_term, body) | Term::Exists(binders_term, body) => {
                binders(binders_term, visit);
                body.visit(visit);
            }
            Term::Lam(params, body) => {
                for (pat, typ) in params {
                    pat.visit(visit);
                    typ.visit(visit);
                }
                body.visit(visit);
            }
            Term::Not(term) | Term::BNot(term) | Term::Neg(term) => term.visit(visit),
            Term::Tuple(terms) | Term::List(terms) | Term::OrElse(terms) => {
                terms.iter().for_each(|term| term.visit(visit));
            }
            Term::Match(terms, arms) => {
                terms.iter().for_each(|term| term.visit(visit));
                for arm in arms {
                    arm.pats.iter().for_each(|pat| pat.visit(visit));
                    arm.body.visit(visit);
                }
            }
            Term::Do(stmts) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Bind(pat, term) | Stmt::Let(pat, term) => {
                            pat.visit(visit);
                            term.visit(visit);
                        }
                        Stmt::BindOr(pat, term, term_else) | Stmt::LetOr(pat, term, term_else) => {
                            pat.visit(visit);
                            term.visit(visit);
                            term_else.visit(visit);
                        }
                        Stmt::Term(term) => term.visit(visit),
                    }
                }
            }
            Term::If(term_cond, term_then, term_else) => {
                term_cond.visit(visit);
                term_then.visit(visit);
                term_else.visit(visit);
            }
        }
    }

    /// Rewrites every name of the term in place.
    pub fn names_mut(&mut self, rewrite: &mut dyn FnMut(&mut Name)) {
        let binders = |binders: &mut [Binder], rewrite: &mut dyn FnMut(&mut Name)| {
            for binder in binders {
                rewrite(&mut binder.name);
                binder.typ.names_mut(rewrite);
            }
        };
        match self {
            Term::Name(name) => rewrite(name),
            Term::Sort(_) | Term::Nat(_) | Term::Int(_) | Term::Str(_) | Term::Wild => {}
            Term::App(head, args) => {
                head.names_mut(rewrite);
                args.iter_mut().for_each(|arg| arg.names_mut(rewrite));
            }
            Term::Arrow(term_l, term_r)
            | Term::Infix(_, term_l, term_r)
            | Term::Ascribe(term_l, term_r)
            | Term::Matches(term_l, term_r)
            | Term::Index(term_l, term_r) => {
                term_l.names_mut(rewrite);
                term_r.names_mut(rewrite);
            }
            Term::Forall(binders_term, body) | Term::Exists(binders_term, body) => {
                binders(binders_term, rewrite);
                body.names_mut(rewrite);
            }
            Term::Lam(params, body) => {
                for (pat, typ) in params {
                    pat.names_mut(rewrite);
                    typ.names_mut(rewrite);
                }
                body.names_mut(rewrite);
            }
            Term::Not(term) | Term::BNot(term) | Term::Neg(term) => term.names_mut(rewrite),
            Term::Tuple(terms) | Term::List(terms) | Term::OrElse(terms) => {
                terms.iter_mut().for_each(|term| term.names_mut(rewrite));
            }
            Term::Match(terms, arms) => {
                terms.iter_mut().for_each(|term| term.names_mut(rewrite));
                for arm in arms {
                    arm.pats.iter_mut().for_each(|pat| pat.names_mut(rewrite));
                    arm.body.names_mut(rewrite);
                }
            }
            Term::Do(stmts) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Bind(pat, term) | Stmt::Let(pat, term) => {
                            pat.names_mut(rewrite);
                            term.names_mut(rewrite);
                        }
                        Stmt::BindOr(pat, term, term_else) | Stmt::LetOr(pat, term, term_else) => {
                            pat.names_mut(rewrite);
                            term.names_mut(rewrite);
                            term_else.names_mut(rewrite);
                        }
                        Stmt::Term(term) => term.names_mut(rewrite),
                    }
                }
            }
            Term::If(term_cond, term_then, term_else) => {
                term_cond.names_mut(rewrite);
                term_then.names_mut(rewrite);
                term_else.names_mut(rewrite);
            }
        }
    }
}

// == Declarations

/// One constructor of an inductive type or proposition.
#[derive(Clone, Debug, PartialEq)]
pub struct Ctor {
    /// A comment printed above the constructor.
    pub doc: Option<String>,
    pub name: Name,
    /// The variables and hypotheses, in order.
    pub binders: Vec<Binder>,
    /// The argument types and result, or the conclusion.
    pub typ: Term,
}

/// An inductive type or proposition.
#[derive(Clone, Debug, PartialEq)]
pub struct Inductive {
    pub name: Name,
    /// The parameters, fixed across the constructors.
    pub params: Vec<Binder>,
    /// The type after the parameters: a sort, or indices ending in one.
    pub typ: Term,
    pub ctors: Vec<Ctor>,
    /// Classes to derive instances of.
    pub derives: Vec<Name>,
}

/// A structure with its fields in order.
#[derive(Clone, Debug, PartialEq)]
pub struct Structure {
    pub name: Name,
    /// The constructor, named so that it matches a struct declared as an inductive.
    pub ctor: Name,
    pub params: Vec<Binder>,
    pub fields: Vec<(Name, Term)>,
    pub derives: Vec<Name>,
}

/// The keyword a definition is introduced by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKeyword {
    Def,
    Abbrev,
    Theorem,
    /// `instance`, whose name is not printed.
    Instance,
}

/// A definition with a body.
#[derive(Clone, Debug, PartialEq)]
pub struct Def {
    pub keyword: DefKeyword,
    /// Whether the body uses an axiom and cannot be compiled.
    pub is_noncomputable: bool,
    pub name: Name,
    pub params: Vec<Binder>,
    pub typ: Term,
    pub body: Term,
}

/// A constant declared without a body.
#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub name: Name,
    pub typ: Term,
}

/// The forms of a declaration.
#[derive(Clone, Debug, PartialEq)]
pub enum DeclKind {
    Inductive(Inductive),
    Structure(Structure),
    Def(Def),
    Axiom(Constant),
    Opaque(Constant),
    /// Declarations that refer to each other.
    Mutual(Vec<Decl>),
    /// `variable` binders shared by the declarations after it.
    Variable(Vec<Binder>),
}

/// A declaration with the comment printed above it.
#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub doc: Option<String>,
    pub kind: DeclKind,
}

impl Decl {
    /// A declaration without a comment.
    pub fn new(kind: DeclKind) -> Self {
        Decl { doc: None, kind }
    }

    /// The names the declaration declares, not counting constructors and fields.
    pub fn names(&self) -> Vec<&Name> {
        match &self.kind {
            DeclKind::Inductive(inductive) => vec![&inductive.name],
            DeclKind::Structure(structure) => vec![&structure.name],
            DeclKind::Def(def) => vec![&def.name],
            DeclKind::Axiom(constant) | DeclKind::Opaque(constant) => vec![&constant.name],
            DeclKind::Mutual(decls) => decls.iter().flat_map(Decl::names).collect(),
            DeclKind::Variable(_) => Vec::new(),
        }
    }

    /// Visits every term of the declaration.
    pub fn visit<'a>(&'a self, visit: &mut dyn FnMut(&'a Term)) {
        let binders = |binders: &'a [Binder], visit: &mut dyn FnMut(&'a Term)| {
            binders.iter().for_each(|binder| binder.typ.visit(visit));
        };
        match &self.kind {
            DeclKind::Inductive(inductive) => {
                binders(&inductive.params, visit);
                inductive.typ.visit(visit);
                for ctor in &inductive.ctors {
                    binders(&ctor.binders, visit);
                    ctor.typ.visit(visit);
                }
            }
            DeclKind::Structure(structure) => {
                binders(&structure.params, visit);
                structure
                    .fields
                    .iter()
                    .for_each(|(_, typ)| typ.visit(visit));
            }
            DeclKind::Def(def) => {
                binders(&def.params, visit);
                def.typ.visit(visit);
                def.body.visit(visit);
            }
            DeclKind::Axiom(constant) | DeclKind::Opaque(constant) => constant.typ.visit(visit),
            DeclKind::Mutual(decls) => decls.iter().for_each(|decl| decl.visit(visit)),
            DeclKind::Variable(binders_decl) => binders(binders_decl, visit),
        }
    }

    /// Rewrites every name of the declaration in place, declared or mentioned.
    pub fn names_mut(&mut self, rewrite: &mut dyn FnMut(&mut Name)) {
        let binders = |binders: &mut [Binder], rewrite: &mut dyn FnMut(&mut Name)| {
            for binder in binders {
                rewrite(&mut binder.name);
                binder.typ.names_mut(rewrite);
            }
        };
        match &mut self.kind {
            DeclKind::Inductive(inductive) => {
                rewrite(&mut inductive.name);
                binders(&mut inductive.params, rewrite);
                inductive.typ.names_mut(rewrite);
                for ctor in &mut inductive.ctors {
                    rewrite(&mut ctor.name);
                    binders(&mut ctor.binders, rewrite);
                    ctor.typ.names_mut(rewrite);
                }
                inductive.derives.iter_mut().for_each(&mut *rewrite);
            }
            DeclKind::Structure(structure) => {
                rewrite(&mut structure.name);
                rewrite(&mut structure.ctor);
                binders(&mut structure.params, rewrite);
                for (name, typ) in &mut structure.fields {
                    rewrite(name);
                    typ.names_mut(rewrite);
                }
                structure.derives.iter_mut().for_each(&mut *rewrite);
            }
            DeclKind::Def(def) => {
                rewrite(&mut def.name);
                binders(&mut def.params, rewrite);
                def.typ.names_mut(rewrite);
                def.body.names_mut(rewrite);
            }
            DeclKind::Axiom(constant) | DeclKind::Opaque(constant) => {
                rewrite(&mut constant.name);
                constant.typ.names_mut(rewrite);
            }
            DeclKind::Mutual(decls) => decls.iter_mut().for_each(|decl| decl.names_mut(rewrite)),
            DeclKind::Variable(binders_decl) => binders(binders_decl, rewrite),
        }
    }
}

// == Files

/// One Lean file: its module path and its declarations in order.
///
/// The imports are not stored: `imports` reads them off the names.
#[derive(Clone, Debug, PartialEq)]
pub struct File {
    pub path: ModPath,
    /// A comment printed at the top of the file.
    pub doc: String,
    /// Modules to import besides those the names mention.
    pub imports_extra: Vec<ModPath>,
    /// Options set for the whole file, besides those every file sets.
    pub options: Vec<(&'static str, &'static str)>,
    pub decls: Vec<Decl>,
}

impl File {
    /// The modules the file imports: those of the names it mentions, sorted.
    pub fn imports(&self) -> Vec<ModPath> {
        let mut imports: Vec<ModPath> = self.imports_extra.clone();
        let mut add = |name: &Name| {
            if !name.module.is_none() && name.module != self.path {
                imports.push(name.module.clone());
            }
        };
        for decl in &self.decls {
            decl.visit(&mut |term| {
                if let Term::Name(name) = term {
                    add(name);
                }
            });
        }
        imports.sort();
        imports.dedup();
        imports
    }
}
