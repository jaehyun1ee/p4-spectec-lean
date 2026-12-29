/-
Prints the axioms the theorems about the P4 specification depend on.
`#guard_msgs` fails this file when a list changes, `sorryAx` included.
`main_soundness` is not proved: its list has `sorryAx`, and the axioms
of the specification that the typing relation in its statement uses.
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

/--
info: 'SpecProof.P4.sound_of_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sound_of_keeps

/--
info: 'SpecProof.P4.main_soundness' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 Stdlib.add_map,
 Stdlib.adds_map,
 Stdlib.diff_set,
 Stdlib.union_set,
 Stdlib.unions_set,
 Stdlib.update_map]
-/
#guard_msgs in
#print axioms main_soundness
