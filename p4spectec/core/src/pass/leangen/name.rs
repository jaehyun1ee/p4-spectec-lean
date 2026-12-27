//! Base texts and uniqueness for the names the generator makes
//!
//! A name keeps specification text; `print::ident` spells it.
//! This module chooses that text where the specification has none:
//! `ctor` names a case after its atoms, `var` names a variable under
//! its iterations, and `Names` keeps the spellings of one scope apart
//! by giving a later one a numeric disambiguator.
//!
//! ```text
//! `% -> % : %`     arrow_colon
//! t under `*`      ts
//! second `tuple`   Seg { text: tuple, index: 1 }
//! ```

use std::collections::HashSet;

use crate::lang::{al::ast::*, common::notation::atom, data::notation::tree};

use super::{
    ast::{NameKind, Seg},
    print,
};

// == Scopes

/// The spellings taken in one scope.
#[derive(Clone, Default)]
pub struct Names {
    taken: HashSet<String>,
}

impl Names {
    /// A scope in which the given spellings are already taken.
    pub fn new(taken: impl IntoIterator<Item = String>) -> Self {
        Names { taken: taken.into_iter().collect() }
    }

    /// Takes the spelling of `text` under `prefix`, with the first free disambiguator.
    pub fn unique_in(&mut self, prefix: &str, kind: NameKind, text: &str) -> Seg {
        let lean = print::ident(kind, text);
        let mut index = 0;
        loop {
            let lean_unique = if index == 0 {
                format!("{prefix}{lean}")
            } else {
                format!("{prefix}{lean}_{index}")
            };
            if self.taken.insert(lean_unique) {
                return Seg { text: text.into(), index };
            }
            index += 1;
        }
    }

    /// Takes the spelling of `text`, with the first free disambiguator.
    pub fn unique(&mut self, kind: NameKind, text: &str) -> Seg {
        self.unique_in("", kind, text)
    }
}

// == Notation

/// The word for an atom in a constructor name, and whether it is a bracket.
fn atom_word(atom: &atom::Atom) -> (String, bool) {
    use atom::Atom;
    let (text, is_bracket) = match atom {
        Atom::Keyword(text) | Atom::Tag(text) => return (String::from(text.as_str()), false),
        Atom::Operator(text) => return (String::from(text.as_str()), false),
        Atom::Sub => ("sub", false),
        Atom::Sup => ("sup", false),
        Atom::Turnstile => ("turnstile", false),
        Atom::Tilesturn => ("tilesturn", false),
        Atom::Arrow => ("arrow", false),
        Atom::ArrowSub => ("arrow_sub", false),
        Atom::DoubleArrowSub => ("darrow_sub", false),
        Atom::DoubleArrowLong => ("darrow_long", false),
        Atom::SqArrow => ("sqarrow", false),
        Atom::SqArrowStar => ("sqarrow_star", false),
        Atom::Dot => ("dot", false),
        Atom::Dot2 => ("dot2", false),
        Atom::Dot3 => ("dot3", false),
        Atom::Semicolon => ("semi", false),
        Atom::Colon => ("colon", false),
        Atom::ColonEq => ("coloneq", false),
        Atom::Tilde2 => ("tilde2", false),
        Atom::Backslash => ("bslash", false),
        Atom::LAngle => ("langle", true),
        Atom::RAngle => ("rangle", true),
        Atom::LParen => ("lparen", true),
        Atom::RParen => ("rparen", true),
        Atom::LBrack => ("lbrack", true),
        Atom::RBrack => ("rbrack", true),
        Atom::LBrace => ("lbrace", true),
        Atom::RBrace => ("rbrace", true),
    };
    (text.to_string(), is_bracket)
}

/// Collects the atoms of a mixop in notation order.
fn atoms<'a>(mixop: &'a tree::Mixop, atoms_found: &mut Vec<&'a atom::Atom>) {
    match mixop {
        tree::Mixop::Arg => {}
        tree::Mixop::Atom(atom) => atoms_found.push(&atom.node),
        tree::Mixop::Brack(atom_l, mixop_inner, atom_r) => {
            atoms_found.push(&atom_l.node);
            atoms(mixop_inner, atoms_found);
            atoms_found.push(&atom_r.node);
        }
        tree::Mixop::Infix(mixop_l, atom, mixop_r) => {
            atoms(mixop_l, atoms_found);
            atoms_found.push(&atom.node);
            atoms(mixop_r, atoms_found);
        }
        tree::Mixop::Seq(mixops) => {
            for mixop in mixops {
                atoms(mixop, atoms_found);
            }
        }
    }
}

/// Names the constructor of a case after its atoms: `% -> % : %` is `arrow_colon`.
///
/// Brackets name a case only when it has no other atom,
/// and a case without atoms is `mk`.
pub fn ctor(mixop: &tree::Mixop) -> String {
    let mut atoms_found = Vec::new();
    atoms(mixop, &mut atoms_found);
    let words: Vec<(String, bool)> = atoms_found.into_iter().map(atom_word).collect();
    let has_plain = words.iter().any(|(_, is_bracket)| !is_bracket);
    let texts: Vec<&str> = words
        .iter()
        .filter(|(_, is_bracket)| !has_plain || !*is_bracket)
        .map(|(text, _)| text.as_str())
        .collect();
    if texts.is_empty() { "mk".to_string() } else { texts.join("_") }
}

/// The shape of a mixop as text, which identifies a case within its type.
pub fn key_mixop(mixop: &tree::Mixop) -> String {
    match mixop {
        tree::Mixop::Arg => "%".to_string(),
        tree::Mixop::Atom(atom) => format!("{:?}", atom.node),
        tree::Mixop::Brack(atom_l, mixop_inner, atom_r) => {
            format!("{:?}({}){:?}", atom_l.node, key_mixop(mixop_inner), atom_r.node)
        }
        tree::Mixop::Infix(mixop_l, atom, mixop_r) => {
            format!("({}){:?}({})", key_mixop(mixop_l), atom.node, key_mixop(mixop_r))
        }
        tree::Mixop::Seq(mixops) => {
            let keys: Vec<String> = mixops.iter().map(key_mixop).collect();
            format!("[{}]", keys.join(" "))
        }
    }
}

// == Variables

/// Names a variable under its iterations: `t*` is `ts` and `t?` is `t_opt`.
pub fn var(name: &Name, iters: &[Iter]) -> String {
    let mut text = String::from(name.id().node.as_ref());
    for iter in iters {
        match iter {
            Iter::List => text.push('s'),
            Iter::Opt => text.push_str("_opt"),
        }
    }
    text
}
