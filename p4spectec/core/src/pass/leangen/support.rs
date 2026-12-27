//! Names of the fixed Lean files the generated files import
//!
//! The support files are written by hand and copied next to the output:
//! `SpecTec.Prelude` holds what the generated terms use,
//! and `SpecTec.Builtin` defines the builtin functions whose meaning is fixed.
//! This module is the only place that knows their names.

use super::ast::{Name, NameKind, Seg};

/// The module of the helpers every generated file may use.
pub const MODULE_PRELUDE: &str = "SpecTec.Prelude";
/// The module of the builtin functions defined by hand.
pub const MODULE_BUILTIN: &str = "SpecTec.Builtin";
/// The module of the helpers of the interaction trees.
pub const MODULE_EXEC: &str = "SpecTec.Exec";
/// The namespace of the builtin functions defined by hand.
pub const NAMESPACE_BUILTIN: &str = "SpecTec.Builtin";

/// The truth value of a proposition, for a condition used as a `bool` value.
pub fn bool_of() -> Name {
    Name::support(MODULE_PRELUDE, "SpecTec.boolOf")
}

/// The computation that fails unless a condition holds.
pub fn check() -> Name {
    Name::support(MODULE_EXEC, "SpecTec.check")
}

/// The computation that returns the value of an option, or fails.
pub fn of_option() -> Name {
    Name::support(MODULE_EXEC, "SpecTec.ofOption")
}

/// The computation that reports whether another produced a result.
pub fn attempt() -> Name {
    Name::support(MODULE_EXEC, "SpecTec.attempt")
}

/// The pair of the values of two options.
pub fn zip_option() -> Name {
    Name::support(MODULE_EXEC, "SpecTec.zipOption")
}

/// The one-character text at a position of a text.
pub fn text_get() -> Name {
    Name::support(MODULE_PRELUDE, "SpecTec.textGet?")
}

/// The characters of a text from a position.
pub fn text_slice() -> Name {
    Name::support(MODULE_PRELUDE, "SpecTec.textSlice")
}

/// A text with one character replaced.
pub fn text_set() -> Name {
    Name::support(MODULE_PRELUDE, "SpecTec.textSet")
}

/// The constructor of a specification struct, whichever way it is declared.
pub fn ctor_struct(name_typ: &Name) -> Name {
    name_typ.member(NameKind::Ctor, Seg::new("mk"))
}

/// The builtin functions `SpecTec.Builtin` defines, by specification name.
///
/// The interpreter binds builtins by name as well;
/// a builtin missing here is declared without a body.
pub const BUILTINS: &[&str] = &[
    "nat_to_int",
    "int_to_nat",
    "sum_nat",
    "sum_int",
    "max_nat",
    "max_int",
    "min_nat",
    "min_int",
    "rev_",
    "concat_",
    "partition_",
    "pow2",
];

/// The hand-written definition of a builtin function.
pub fn builtin(text: &str) -> Name {
    Name::support(MODULE_BUILTIN, &format!("{NAMESPACE_BUILTIN}.{text}"))
}

/// The Lean toolchain the generated files are checked with.
pub const TOOLCHAIN: &str = include_str!("../../../../lean/lean-toolchain");

/// The fixed Lean files, as paths under the output directory and their text.
pub const FILES: &[(&str, &str)] = &[
    ("SpecTec/Prelude.lean", include_str!("../../../../lean/SpecTec/Prelude.lean")),
    ("SpecTec/Builtin.lean", include_str!("../../../../lean/SpecTec/Builtin.lean")),
    ("SpecTec/Exec.lean", include_str!("../../../../lean/SpecTec/Exec.lean")),
];
