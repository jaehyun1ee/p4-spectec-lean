/-
Prints what the proofs of MiniProof.lean rest on, and fails when that
changes. Written by hand.

The three axioms below are the ones of Lean's own library. A proof closed
with `sorry` would list `sorryAx` here and fail the check.
-/
import MiniProof

open MiniProof

/-- info: 'MiniProof.is_numeric_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_numeric_returns

/-- info: 'MiniProof.type_eq_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms type_eq_returns

/-- info: 'MiniProof.type_eq_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms type_eq_fails

/-- info: 'MiniProof.width_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_returns

/-- info: 'MiniProof.cast_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cast_returns

/-- info: 'MiniProof.cast_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cast_never_stuck

/-- info: 'MiniProof.spin_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spin_never_stuck

/--
info: 'MiniProof.type_eq_bool_int_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms type_eq_bool_int_stuck

/--
info: 'MiniProof.orElse_spin_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms orElse_spin_never_stuck
