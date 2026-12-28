/-
Checks on the soundness proof of the small language. Written by hand.

The first part walks a few closed trees, to see that the theorem is about
trees that behave differently: one ends, one does not end, one fails. The
second part prints the axioms each theorem depends on; `#guard_msgs`
fails this file when the list changes, `sorryAx` included.
-/
import LoopProof

open LoopTree LoopProof

/-- A host that answers every read with `answer`. -/
def hostReads (answer : Bool) {X : Type} (ev : HostE X) : X :=
  match X, ev with
  | _, HostE.host (Exec.Req.Loop (Exec.Req_Loop.read _)) => some answer
  | _, HostE.host _ => none

def run (answer : Bool) (s : Loop.stmt) : Option (Option Unit) :=
  walk (hostReads answer) 200 (tree (Exec.Req.Loop (Exec.Req_Loop.Eval_stmt s)))

def skip : Loop.stmt := Loop.stmt.SKIP
def lit (b : Bool) : Loop.expr := Loop.expr.LIT (Loop.val.BV b)
def num (n : Nat) : Loop.expr := Loop.expr.LIT (Loop.val.NV n)

-- typed, and it ends
#guard run true (Loop.stmt.IF (Loop.expr.LT (num 1) (num 2)) skip skip) == some (some ())
-- typed, and the loop ends when the host reads `false`
#guard run false (Loop.stmt.WHILE (Loop.expr.READ 0) skip) == some (some ())
-- typed, and the loop does not end within the steps when the host reads `true`
#guard run true (Loop.stmt.WHILE (Loop.expr.READ 0) skip) == none
#guard run true forever == none
-- untyped: the condition is a number, and the run fails
#guard run true (Loop.stmt.IF (num 0) skip skip) == some none
-- typed: the first alternative fails, and the second is run
#guard run true (Loop.stmt.TRY (Loop.stmt.IF (num 0) skip skip) skip) == some (some ())
-- typed: the first alternative does not end, and neither does the whole
#guard run true (Loop.stmt.TRY forever skip) == none

/--
info: 'LoopProof.stmt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stmt_sound

/--
info: 'LoopProof.expr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms expr_sound

/--
info: 'LoopProof.forever_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms forever_sound

/--
info: 'LoopProof.SatO.close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SatO.close
