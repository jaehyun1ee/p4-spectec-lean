/-
Prints the axioms the theorems about the P4 specification depend on.
`#guard_msgs` fails this file when a list changes, `sorryAx` included.
-/
import SpecProof

open SpecProof SpecProof.P4

/--
info: 'SpecProof.P4.body_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms body_keeps

/--
info: 'SpecProof.P4.tree_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tree_keeps

/--
info: 'SpecProof.P4.evalCtx_enter_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evalCtx_enter_total

/--
info: 'SpecProof.P4.un_op_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms un_op_sound

/--
info: 'SpecProof.P4.bin_plus_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bin_plus_sound
