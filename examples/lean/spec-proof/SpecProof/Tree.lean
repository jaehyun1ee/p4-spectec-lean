/-
Interaction trees (`itreeS` of CRIS) for the bodies of a specification,
whatever its request type is. Written by hand, after `MiniTree.lean`.

A generated body is generic in its monad. With the monad `Open Req` the
two ways a body asks become events:

  `call req`  →  the event `CallE.call req`
  `host req`  →  the event `HostE.host req`

`tree body req` answers each `call` event with the body it names, again
and again, so only `host` events are left. No fuel is involved: a body
that never stops is a tree that never ends.
-/
import itreeS

open itreeS

namespace SpecProof

/-- Asks for a definition of the specification; `none` is failure. -/
inductive CallE (Req : Type → Type 1) : Type → Type 1 where
  | call {A : Type} (req : Req A) : CallE Req (Option A)

/-- Asks the host for an extern or a definition without a body; `none` is failure. -/
inductive HostE (Req : Type → Type 1) : Type → Type 1 where
  | host {A : Type} (req : Req A) : HostE Req (Option A)

/-- The tree monad of an open body: both kinds of events are in it. -/
abbrev Open (Req : Type → Type 1) := itree (CallE Req +' HostE Req)

/-- The bodies of a specification, as trees: the nested requests of each are events. -/
abbrev Bodies (Req : Type → Type 1) := {A : Type} → Req A → Open Req (Option A)

variable {Req : Type → Type 1}

/-- Answers every `call` event of a tree with `answer`, including those of the answers. -/
def unfold (answer : {X : Type} → CallE Req X → Open Req X) {R : Type} :
    Open Req R → itree (HostE Req) R :=
  ITree.iter (fun tr =>
    match observe tr with
    | itreeF.RetF value => Ret (Sum.inr value)
    | itreeF.TauF tr' => Ret (Sum.inl tr')
    | itreeF.VisF (sum1.inl1 ev) k => Ret (Sum.inl (ITree.bind (answer ev) k))
    | itreeF.VisF (sum1.inr1 ev) k => Vis ev (fun x => Ret (Sum.inl (k x))))

/-- The body a `call` event names. -/
def answer (body : Bodies Req) {X : Type} (ev : CallE Req X) : Open Req X :=
  match X, ev with
  | _, CallE.call req => body req

/-- A request as a closed tree: only host events are left. -/
def tree (body : Bodies Req) {A : Type} (req : Req A) : itree (HostE Req) (Option A) :=
  unfold (answer body) (body req)

/--
Walks a tree for at most `steps` steps, for checking small inputs.
The outer `none` is steps running out.
-/
def walk {E : Type → Type 1} {R : Type} (host : {X : Type} → E X → X) :
    Nat → itree E R → Option R
  | 0, _ => none
  | steps + 1, tr =>
    match observe tr with
    | itreeF.RetF value => some value
    | itreeF.TauF tr' => walk host steps tr'
    | itreeF.VisF ev k => walk host steps (k (host ev))

/-- A host that answers no request. -/
def noHost {X : Type} (ev : HostE Req X) : X :=
  match X, ev with
  | _, HostE.host _ => none

end SpecProof
