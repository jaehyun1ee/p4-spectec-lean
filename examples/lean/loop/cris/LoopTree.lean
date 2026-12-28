/-
Ties the generated bodies of the example to the interaction trees of CRIS
(`itreeS`). Written by hand, after `MiniTree.lean` of the first example.

A generated body is generic in its monad. Here the monad is `itree` over
two kinds of events, and the two ways a body asks become events:

  `call req`  →  the event `CallE.call req`
  `host req`  →  the event `HostE.host req`

`body req` is then one body as a tree with both kinds of events in it.
`tree req` answers each `call` event with the body it names, again and
again, so only `host` events are left. No fuel is involved: a body that
never stops is a tree that never ends.
-/
import itreeS
import Loop

open itreeS

namespace LoopTree

/-- Asks for a definition of the specification; `none` is failure. -/
inductive CallE : Type → Type 1 where
  | call {A : Type} (req : Exec.Req A) : CallE (Option A)

/-- Asks the host for an extern or a definition without a body; `none` is failure. -/
inductive HostE : Type → Type 1 where
  | host {A : Type} (req : Exec.Req A) : HostE (Option A)

/-- One body as a tree: its nested requests are events, not yet answered. -/
def body {A : Type} (req : Exec.Req A) : itree (CallE +' HostE) (Option A) :=
  (Exec.handle (m := itree (CallE +' HostE))
    (fun req' => OptionT.mk (ITree.trigger _ (inr1 (HostE.host req'))))
    (fun req' => OptionT.mk (ITree.trigger _ (inl1 (CallE.call req'))))
    req).run

/-- Answers every `call` event of a tree with `answer`, including those of the answers. -/
def unfold (answer : {X : Type} → CallE X → itree (CallE +' HostE) X) {R : Type} :
    itree (CallE +' HostE) R → itree HostE R :=
  ITree.iter (fun tr =>
    match observe tr with
    | itreeF.RetF value => Ret (Sum.inr value)
    | itreeF.TauF tr' => Ret (Sum.inl tr')
    | itreeF.VisF (sum1.inl1 ev) k => Ret (Sum.inl (ITree.bind (answer ev) k))
    | itreeF.VisF (sum1.inr1 ev) k => Vis ev (fun x => Ret (Sum.inl (k x))))

/-- The body a `call` event names. -/
def answer {X : Type} (ev : CallE X) : itree (CallE +' HostE) X :=
  match X, ev with
  | _, CallE.call req => body req

/-- A request as a closed tree: only host events are left. -/
def tree {A : Type} (req : Exec.Req A) : itree HostE (Option A) :=
  unfold answer (body req)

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
def noHost {X : Type} (ev : HostE X) : X :=
  match X, ev with
  | _, HostE.host _ => none

end LoopTree
