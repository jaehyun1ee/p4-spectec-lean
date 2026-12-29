/-
The assumptions of the main soundness theorem. Written by hand.

This is the one file to edit when the theorem needs a narrower scope:
which programs it is about, what the host may answer, and what the
target may hand to the pipeline. Every assumption starts out empty, so
the theorem is first stated for every well-typed program. A condition is
added here when a proof shows where the specification gets stuck without
it. The definitions generated from the specification are never edited.
-/
import SpecProof.P4.Body

namespace SpecProof.P4.Restrict

open SpecProof

/--
The programs the theorem is about, besides being well-typed.
Each condition is one field. There is none yet.
-/
structure Program (program : P4.p4program) (ir : IR.p4programIR) : Prop where

/--
What the host is assumed to answer to a definition the specification
leaves without a body: an extern call, an operation on sets and maps.
Nothing is assumed yet.
-/
def Host : Contract Exec.Req := fun _ _ => True

/-- The packet objects the target hands to the pipeline. Nothing is assumed yet. -/
def Packet (_objectState : Dynamic.objectState) : Prop := True

end SpecProof.P4.Restrict
