/-
Puts the generated bodies of the example in the shape CRIS works with.
Written by hand.

CRIS fixes three things that `MiniTree.lean` chose freely:

  events    a family `Type (g+1) → Type (g+2)`, so an answer is lifted
  failure   no answer `none`: a stuck tree, UB or NB by a mode bit
  a module  functions `Any → itree _ Any` under names, here only `entry`

Nested requests are closed here, before the module, with `CRIS.iterC`:
a request of the specification is not a `callE.Call` of CRIS. Failure
stays an `Option` while bodies run, since a body may try the next rule
after a failed request, and becomes stuck only at the end of `tree`.
-/
import CRIS.Modules.LMod
import Mini

open itreeS
open scoped itreeS.ITreeNotations

namespace MiniCris

universe g

/-- Asks for a definition of the specification; `none` is failure. -/
inductive CallE : CRIS.iEvent.{g} where
  | call {A : Type} (req : Exec.Req A) : CallE (ULift.{g + 1} (Option A))

/-- How the host answers an extern or a definition without a body. -/
abbrev Host (E : CRIS.iEvent.{g}) :=
  (A : Type) → Exec.Req A → itree E (Option A)

section

variable {E : CRIS.iEvent.{g}}

/-- One body as a tree: its nested requests are `CallE` events. -/
def body (host : Host E) {A : Type} (req : Exec.Req A) : itree (CallE.{g} +' E) (Option A) :=
  (Exec.handle (m := itree (CallE.{g} +' E))
    (fun req' => OptionT.mk (translate (fun _ ev => inr1 ev) _ (host _ req')))
    (fun req' => OptionT.mk
      (ITree.bind (ITree.trigger _ (inl1 (CallE.call req'))) (fun answer => Ret answer.down)))
    req).run

/-- The body a `CallE` event names. -/
def answer (host : Host E) {X : Type (g + 1)} (ev : CallE.{g} X) : itree (CallE.{g} +' E) X :=
  match X, ev with
  | _, CallE.call req => ITree.map ULift.up (body host req)

/-- Answers every `CallE` event of a tree, including those of the answers. -/
def close (host : Host E) {R : Type} : itree (CallE.{g} +' E) R → itree E R :=
  CRIS.iterC (fun tr =>
    match observe tr with
    | itreeF.RetF value => Ret (Sum.inr value)
    | itreeF.TauF tr' => Ret (Sum.inl tr')
    | itreeF.VisF (sum1.inl1 ev) k => Ret (Sum.inl (ITree.bind (answer host ev) k))
    | itreeF.VisF (sum1.inr1 ev) k => Vis ev (fun x => Ret (Sum.inl (k x))))

/--
A request as a closed tree. Failure at the top is stuck:
UB when `ub` holds and NB otherwise.
-/
def tree [CRIS.coreE.{g} -< E] (ub : Bool) (host : Host E) {A : Type} (req : Exec.Req A) :
    itree E A :=
  ITree.bind (close host (body host req))
    (fun result => if ub then CRIS.unwrapU result else CRIS.unwrapN result)

end

/-- A host that answers no request. -/
def noHost {E : CRIS.iEvent.{g}} : Host E :=
  fun _ _ => Ret none

/-- A CRIS module whose entry runs one request and returns its result. -/
def lmod (ub : Bool) {A : Type} (req : Exec.Req A) : CRIS.LMod.t.{g} PUnit :=
  CRIS.LMod.mk
    (Iris.Std.PartialMap.singleton CRIS.fname.entry
      (fun _ =>
        ITree.bind (tree ub noHost req)
          (fun value => Ret (CRIS.Any.upcast (T := ULift.{g} A) ⟨value⟩))))
    (∅, PUnit.unit)

/-- The module as CRIS compiles it: a tree over the core events only. -/
def compiled (ub : Bool) {A : Type} (req : Exec.Req A) :
    CRIS.Any.t.{g} → CRIS.Citree.{g} CRIS.coreE.{g} CRIS.Any.t.{g} :=
  CRIS.LMod.compile (lmod ub req)

end MiniCris
