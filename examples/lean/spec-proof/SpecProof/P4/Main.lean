/-
The main soundness theorem of the P4 specification, for the V1Model
architecture. Written by hand.

The specification gives the pipeline as separate relations: `Init`, then
the packet setup and the stages `Parser` to `Deparse`. The target calls
them in an order the specification does not fix, so the theorem is about
every order: some invariant of the state holds after `Init`, and every
entry of the pipeline started from a state with the invariant does not
fail and ends, if it ends, in a state with the invariant.

`main_soundness` is not proved: its proof is `sorry`.
`sound_of_keeps` is proved, and says what is left: a contract for every
definition that the generated bodies keep.
-/
import SpecProof.P4.Restrict

namespace SpecProof.P4

open SpecProof

/-- The state the pipeline is run on. -/
abbrev State := EvalCtx.evalContext × EvalCtx.arch

/--
The entries of the V1Model pipeline from the state `EC`, `ARCH`:
a request, and the state its result leaves.
-/
inductive Entry (EC : EvalCtx.evalContext) (ARCH : EvalCtx.arch) :
    {A : Type} → Exec.Req A → (A → State) → Prop where
  | init_packet_in (objectState : Dynamic.objectState) (packet : Restrict.Packet objectState) :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Init_packet_in EC ARCH objectState)) id
  | init_packet_out (objectState : Dynamic.objectState) (packet : Restrict.Packet objectState) :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Init_packet_out EC ARCH objectState)) id
  | init_globals (port : Int) :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Init_globals EC ARCH port))
        (fun EC' => (EC', ARCH))
  | setup_preserved_meta_fields (integerLiteral : P4.integerLiteral) :
      Entry EC ARCH
        (Exec.Req.V1model (Exec.Req_V1model.Setup_preserved_meta_fields EC ARCH integerLiteral))
        (fun EC' => (EC', ARCH))
  | parser :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Parser EC ARCH))
        (fun result => (result.1, result.2.1))
  | verify :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Verify EC ARCH))
        (fun result => (result.1, result.2.1))
  | ingress :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Ingress EC ARCH))
        (fun result => (result.1, result.2.1))
  | egress :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Egress EC ARCH))
        (fun result => (result.1, result.2.1))
  | check :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Check EC ARCH))
        (fun result => (result.1, result.2.1))
  | deparse :
      Entry EC ARCH (Exec.Req.V1model (Exec.Req_V1model.Deparse EC ARCH))
        (fun result => (result.1, result.2.1))

/-- The result is not a failure, and its value is good. -/
def Ends {A : Type} (good : A → Prop) (result : Option A) : Prop :=
  ∃ value, result = some value ∧ good value

/--
The pipeline of the program `ir` is sound with the invariant `Inv`.
A tree in `Sat` may not end: an infinite run is sound.
-/
structure SoundWith (ir : IR.p4programIR)
    (Inv : EvalCtx.evalContext → EvalCtx.arch → Prop) : Prop where
  /-- Initialization does not fail, and ends in a state with the invariant. -/
  init :
    Sat Restrict.Host (Ends fun state => Inv state.1 state.2)
      (tree body (Exec.Req.V1model (Exec.Req_V1model.Init ir)))
  /-- An entry from a state with the invariant does not fail, and keeps the invariant. -/
  step : ∀ EC ARCH, Inv EC ARCH →
    ∀ {A : Type} (req : Exec.Req A) (next : A → State), Entry EC ARCH req next →
      Sat Restrict.Host (Ends fun value => Inv (next value).1 (next value).2) (tree body req)

/-- The pipeline of the program `ir` never gets stuck, in whatever order its entries are run. -/
def Sound (ir : IR.p4programIR) : Prop :=
  ∃ Inv, SoundWith ir Inv

/--
What is left of the main theorem: a contract `Post` for every definition,
kept by every generated body, that gives the invariant at the entries.
-/
theorem sound_of_keeps {ir : IR.p4programIR} (Post : Contract Exec.Req)
    (Inv : EvalCtx.evalContext → EvalCtx.arch → Prop)
    (keeps : ∀ {A : Type} (req : Exec.Req A), SatO Restrict.Host Post (Post req) (body req))
    (init : ∀ result, Post (Exec.Req.V1model (Exec.Req_V1model.Init ir)) result →
      Ends (fun state => Inv state.1 state.2) result)
    (step : ∀ EC ARCH, Inv EC ARCH →
      ∀ {A : Type} (req : Exec.Req A) (next : A → State), Entry EC ARCH req next →
        ∀ result, Post req result → Ends (fun value => Inv (next value).1 (next value).2) result) :
    SoundWith ir Inv where
  init := SatO.close keeps (SatO.weaken (keeps _) init)
  step := fun EC ARCH inv _ req next entry =>
    SatO.close keeps (SatO.weaken (keeps req) (step EC ARCH inv req next entry))

/--
Main soundness theorem. A well-typed program within the restriction
never gets stuck in the V1Model pipeline.
-/
theorem main_soundness {program : P4.p4program} {ir : IR.p4programIR}
    (typed : Typing.Program program ir) (restrict : Restrict.Program program ir) :
    Sound ir := by
  sorry

end SpecProof.P4
