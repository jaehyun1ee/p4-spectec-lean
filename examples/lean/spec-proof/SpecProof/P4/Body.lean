/-
The generated bodies of the P4 specification as trees, and the tactic
that tries to show that one of them never fails. Written by hand.
-/
import Spec
import SpecProof.Sat
import Lean

open itreeS

namespace SpecProof.P4

open SpecProof

/-- The tree monad of the bodies of the specification. -/
abbrev M := Open Exec.Req

/-- The body of each request of the specification, asked with `call` and `host` events. -/
def body : Bodies Exec.Req :=
  fun req => (Exec.handle (m := M) host call req).run

/-- Nothing is assumed of the host. -/
def HostOk : Contract Exec.Req := fun _ _ => True

/-- The property tried for every definition: it does not end with a failure. -/
abbrev Total {A : Type} (result : Option A) : Prop := result.isSome = true

/-- A weaker property of the result follows. -/
theorem Holds.weaken {A : Type} {x : OptionT M A} {post post' : Option A → Prop}
    {HostOk Post : Contract Exec.Req} (holds : Holds HostOk Post x post)
    (le : ∀ result, post result → post' result) : Holds HostOk Post x post' :=
  SatO.weaken holds le

theorem Holds.mapM_loop {A B : Type} {f : A → OptionT M B} {post : Option (List B) → Prop}
    {HostOk Post : Contract Exec.Req} (each : ∀ x, Holds HostOk Post (f x) Total)
    (rest : ∀ ys, post (some ys)) :
    ∀ xs acc, Holds HostOk Post (List.mapM.loop f xs acc) post
  | [], acc => Holds.pure (rest _)
  | x :: xs, acc => by
    show Holds HostOk Post (f x >>= fun y => List.mapM.loop f xs (y :: acc)) post
    refine Holds.bind (Holds.weaken (each x) (fun result total => ?_))
    cases result with
    | none => exact Bool.noConfusion total
    | some y => exact Holds.mapM_loop each rest xs (y :: acc)

/--
A traversal whose step never fails does not fail. Nothing is kept about
the list it gives, so a later check on that list is not settled by it.
-/
theorem Holds.mapM_total {A B : Type} {f : A → OptionT M B} {xs : List A}
    {post : Option (List B) → Prop} {HostOk Post : Contract Exec.Req}
    (each : ∀ x, Holds HostOk Post (f x) Total) (rest : ∀ ys, post (some ys)) :
    Holds HostOk Post (List.mapM f xs) post :=
  Holds.mapM_loop each rest xs []

open Lean Elab Tactic Meta in
/--
Finds a hypothesis `∀ …, x = C … → False` about a variable `x` and splits
`x` into its constructors: the branches of a body leave such hypotheses
behind, one per constructor already ruled out.
-/
elab "cases_refuted" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let found ← forallTelescope type fun xs concl => do
      if !concl.isConstOf ``False || xs.size == 0 then return none
      let some (_, lhs, _) := (← inferType xs.back!).eq? | return none
      if lhs.isFVar && !xs.contains lhs then return some lhs.fvarId! else return none
    if let some var := found then
      let goals ← (← getMainGoal).cases var
      replaceMainGoal (goals.map (·.mvarId)).toList
      return
  throwError "no variable is ruled out by a hypothesis"

/-- Closes a branch that cannot be reached. -/
syntax "refute" : tactic

macro_rules
  | `(tactic| refute) => `(tactic| first
      | (simp_all; done)
      | (cases_refuted <;> refute))

/--
Tries to show that a body never fails, whatever its input: it follows
the body with the rules of `Holds`, splits every branch, and assumes of
each request only its contract. It fails when a branch can end with
`failure` and the hypotheses of the branch do not rule it out.
-/
macro "total_body" : tactic =>
  `(tactic| (
      repeat' (first
        | (with_reducible_and_instances apply Holds.pure)
        | (with_reducible_and_instances apply Holds.failure)
        | ((with_reducible_and_instances refine Holds.check_true ?_ ?_); focus (first | rfl | assumption))
        | (with_reducible_and_instances refine Holds.check (fun _ => ?_) (fun _ => ?_))
        | (with_reducible_and_instances apply Holds.attempt)
        | (with_reducible_and_instances refine Holds.mapM_total (fun _ => ?_) (fun _ => ?_))
        | ((with_reducible_and_instances refine Holds.call (fun result post => ?_));
            cases result <;> first | exact Bool.noConfusion post | skip)
        | (with_reducible_and_instances apply Holds.bind)
        | (with_reducible_and_instances apply Holds.orElse)
        | (simp (config := { decide := true }) only [↓reduceIte, Option.elim_some, Option.elim_none,
            Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Total])
        | split)
      all_goals (first | trivial | refute)))

end SpecProof.P4
