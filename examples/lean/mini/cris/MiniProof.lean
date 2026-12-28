/-
First proofs on the generated definitions of the example. Written by hand.

Each theorem ties a generated relation to the generated body of the same
definition: when the relation holds, the tree of the request ends with
that result, and it does not fail on the way.

  `Returns tr value`  a closed tree ends with `value` after silent steps
  `Runs tr value`     a tree with `call` events ends with `value` when
                      every `call` is answered by the body it names
  `RunsO x result`    the same for a body in `OptionT`; `none` is failure

`Runs.returns` carries a `Runs` over to the closed tree `MiniTree.tree`.
The rules after it follow the shapes the generator emits: `pure`,
`failure`, `>>=`, `<|>`, `SpecTec.check`, `SpecTec.attempt` and `call`.
-/
import MiniTree

open itreeS

namespace MiniProof

open MiniTree

-- ============================================================
-- Ending with a value
-- ============================================================

/-- A tree ends with `value` after finitely many silent steps and no event. -/
inductive Returns {E : Type → Type 1} {R : Type} : itree E R → R → Prop where
  | ret (value : R) : Returns (Ret value) value
  | tau {tr : itree E R} {value : R} : Returns tr value → Returns (Tau tr) value

/-- A tree ends with `value` when each `call` event is answered by its body. -/
inductive Runs : {R : Type} → itree (CallE +' HostE) R → R → Prop where
  | ret {R : Type} (value : R) : Runs (Ret value) value
  | tau {R : Type} {tr : itree (CallE +' HostE) R} {value : R} :
      Runs tr value → Runs (Tau tr) value
  | call {R A : Type} (req : Exec.Req A) (k : Option A → itree (CallE +' HostE) R) {value : R} :
      Runs (ITree.bind (body req) k) value → Runs (Vis (inl1 (CallE.call req)) k) value

/-- Running one tree and then another runs their sequence. -/
theorem Runs.bind {R S : Type} {tr : itree (CallE +' HostE) R} {k : R → itree (CallE +' HostE) S}
    {mid : R} {value : S} (first : Runs tr mid) (second : Runs (k mid) value) :
    Runs (ITree.bind tr k) value := by
  induction first with
  | ret mid => rw [bind_ret_l]; exact second
  | tau _ ih => rw [bind_tau]; exact Runs.tau (ih second)
  | call req k' _ ih =>
    rw [bind_vis]
    apply Runs.call
    rw [← bind_bind]
    exact ih second

theorem observe_ret {E : Type → Type 1} {R : Type} (value : R) :
    observe (Ret value : itree E R) = itreeF.RetF value := observe_go _

theorem observe_tau {E : Type → Type 1} {R : Type} (tr : itree E R) :
    observe (Tau tr) = itreeF.TauF tr := observe_go _

theorem observe_vis {E : Type → Type 1} {R X : Type} (ev : E X) (k : X → itree E R) :
    observe (Vis ev k) = itreeF.VisF ev k := observe_go _

/-- One step of `MiniTree.unfold`, stated on the observed tree. -/
theorem unfold_eq {R : Type} (tr : itree (CallE +' HostE) R) :
    unfold answer tr =
      ITree.bind
        (match observe tr with
          | itreeF.RetF value => (Ret (Sum.inr value) : itree HostE (_ ⊕ R))
          | itreeF.TauF tr' => Ret (Sum.inl tr')
          | itreeF.VisF (sum1.inl1 ev) k => Ret (Sum.inl (ITree.bind (answer ev) k))
          | itreeF.VisF (sum1.inr1 ev) k => Vis ev (fun x => Ret (Sum.inl (k x))))
        (fun lr => ITree.on_left lr (fun tr' => Tau (unfold answer tr'))) := by
  unfold unfold
  rw [unfold_iter]
  rfl

/-- Closing a finished tree gives its value. -/
theorem unfold_ret {R : Type} (value : R) :
    unfold answer (Ret value : itree (CallE +' HostE) R) = Ret value := by
  rw [unfold_eq, observe_ret, bind_ret_l]
  rfl

/-- Closing passes a silent step through. -/
theorem unfold_tau {R : Type} (tr : itree (CallE +' HostE) R) :
    unfold answer (Tau tr) = Tau (unfold answer tr) := by
  rw [unfold_eq, observe_tau, bind_ret_l]
  rfl

/-- Closing answers a `call` event with the body of its request, after one silent step. -/
theorem unfold_call {R A : Type} (req : Exec.Req A) (k : Option A → itree (CallE +' HostE) R) :
    unfold answer (Vis (inl1 (CallE.call req)) k) = Tau (unfold answer (ITree.bind (body req) k)) := by
  rw [unfold_eq, observe_vis]
  exact bind_ret_l _ _

/-- A tree that runs to a value is, once closed, a tree that returns it. -/
theorem Runs.returns {R : Type} {tr : itree (CallE +' HostE) R} {value : R}
    (runs : Runs tr value) : Returns (unfold answer tr) value := by
  induction runs with
  | ret value => rw [unfold_ret]; exact Returns.ret value
  | tau _ ih => rw [unfold_tau]; exact Returns.tau ih
  | call req k _ ih => rw [unfold_call]; exact Returns.tau ih

-- ============================================================
-- Rules for the shapes of a generated body
-- ============================================================

/-- The tree monad of an open body. -/
abbrev Open := itree (CallE +' HostE)

/-- How a body asks for another definition: the `call` argument given by `MiniTree.body`. -/
def call {A : Type} (req : Exec.Req A) : OptionT Open A :=
  OptionT.mk (ITree.trigger _ (inl1 (CallE.call req)))

/-- How a body asks the host: the `host` argument given by `MiniTree.body`. -/
def host {A : Type} (req : Exec.Req A) : OptionT Open A :=
  OptionT.mk (ITree.trigger _ (inr1 (HostE.host req)))

/-- The tree of a request is its generated body, asked with `call` and `host`. -/
theorem body_eq {A : Type} (req : Exec.Req A) :
    body req = (Exec.handle (m := Open) host call req).run := rfl

/-- A body in `OptionT` runs to a result; `none` is failure. -/
def RunsO {A : Type} (x : OptionT Open A) (result : Option A) : Prop :=
  Runs x.run result

namespace RunsO

theorem pure {A : Type} (value : A) : RunsO (Pure.pure value) (some value) :=
  Runs.ret _

theorem failure {A : Type} : RunsO (failure : OptionT Open A) none :=
  Runs.ret _

/-- The first part succeeds: the rest decides the result. -/
theorem bind {A B : Type} {x : OptionT Open A} {f : A → OptionT Open B} {mid : A}
    {result : Option B} (first : RunsO x (some mid)) (second : RunsO (f mid) result) :
    RunsO (x >>= f) result := by
  show Runs (ITree.bind x.run (fun (o : Option A) =>
    (match o with | some a => (f a).run | none => (Ret none : Open (Option B))))) result
  exact Runs.bind first second

/-- The first part fails: so does the whole. -/
theorem bind_none {A B : Type} {x : OptionT Open A} {f : A → OptionT Open B}
    (first : RunsO x none) : RunsO (x >>= f) none := by
  show Runs (ITree.bind x.run (fun (o : Option A) =>
    (match o with | some a => (f a).run | none => (Ret none : Open (Option B))))) none
  exact Runs.bind first (Runs.ret _)

/-- The first alternative succeeds: the second is not tried. -/
theorem orElse_left {A : Type} {x y : OptionT Open A} {value : A}
    (first : RunsO x (some value)) : RunsO (x <|> y) (some value) := by
  unfold RunsO
  rw [OptionT.run_orElse]
  show Runs (ITree.bind x.run (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : Open (Option A))))) (some value)
  exact Runs.bind first (Runs.ret _)

/-- The first alternative fails: the second decides the result. -/
theorem orElse_right {A : Type} {x y : OptionT Open A} {result : Option A}
    (first : RunsO x none) (second : RunsO y result) : RunsO (x <|> y) result := by
  unfold RunsO
  rw [OptionT.run_orElse]
  show Runs (ITree.bind x.run (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : Open (Option A))))) result
  exact Runs.bind first second

theorem check_true {cond : Bool} (holds : cond = true) :
    RunsO (SpecTec.check (m := Open) cond) (some ()) := by
  subst holds
  exact Runs.ret _

theorem check_false {cond : Bool} (fails : cond = false) :
    RunsO (SpecTec.check (m := Open) cond) none := by
  subst fails
  exact Runs.ret _

/-- `attempt` turns the result of a body, failure included, into a value. -/
theorem attempt {A : Type} {x : OptionT Open A} {result : Option A} (runs : RunsO x result) :
    RunsO (SpecTec.attempt x) (some result) := by
  show Runs (ITree.bind x.run (fun (o : Option A) => (Ret (some o) : Open (Option (Option A)))))
    (some result)
  exact Runs.bind runs (Runs.ret _)

/-- A request runs to what its body runs to. -/
theorem call {A : Type} {req : Exec.Req A} {result : Option A} (runs : Runs (body req) result) :
    RunsO (MiniProof.call req) result := by
  apply Runs.call
  rw [bind_ret_r]
  exact runs

end RunsO

-- ============================================================
-- A tactic that picks the rule for each line of a body
-- ============================================================

/-- Settles the condition of a `SpecTec.check`: by computation, or from the hypotheses. -/
macro "run_check" : tactic =>
  `(tactic| first | rfl | assumption | focus (simp [*]; done))

/--
Proves `RunsO body result` by following the body: at each line it tries
the rules above, the successful reading before the failing one. A request
is closed by a hypothesis `Runs (body req) result`, so the facts about the
requests of the body are stated with `have` before calling it.
-/
syntax "run_body" : tactic

macro_rules
  | `(tactic| run_body) => `(tactic| (
      -- settle the branches and patterns that the known constructors decide
      try simp only [↓reduceIte, Bool.false_eq_true, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true,
        Option.isSome_some, Option.isSome_none,
        Bool.not_false]
      first
      | with_reducible_and_instances exact RunsO.pure _
      | with_reducible_and_instances exact RunsO.failure
      | ((with_reducible_and_instances refine RunsO.check_true ?_); run_check)
      | ((with_reducible_and_instances refine RunsO.check_false ?_); run_check)
      | ((with_reducible_and_instances apply RunsO.call); assumption)
      | ((with_reducible_and_instances apply RunsO.attempt); run_body)
      | ((with_reducible_and_instances apply RunsO.bind); run_body; run_body)
      | ((with_reducible_and_instances apply RunsO.bind_none); run_body)
      | ((with_reducible_and_instances apply RunsO.orElse_left); run_body)
      | ((with_reducible_and_instances refine RunsO.orElse_right ?_ ?_); run_body; run_body)))

/-- The derived `==` of a generated type holds on equal values. -/
theorem baseType_beq_self (baseType : Test.baseType) : (baseType == baseType) = true := by
  cases baseType <;> rfl

/-- The derived `==` of a generated type tells different values apart. -/
theorem baseType_beq_false {baseType baseType' : Test.baseType} (differ : baseType ≠ baseType') :
    (baseType == baseType') = false := by
  cases baseType <;> cases baseType' <;> first | rfl | exact absurd rfl differ

-- ============================================================
-- A definition without recursion: `$is_numeric`
-- ============================================================

/-- When `$is_numeric(b) = r` holds as a relation, its request runs to `r`. -/
theorem is_numeric_runs {baseType : Test.baseType} {result : Bool}
    (holds : Test.is_numeric baseType result) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.is_numeric baseType))) (some result) := by
  show RunsO (Exec.Test_is_numeric call baseType) (some result)
  unfold Exec.Test_is_numeric
  cases holds with
  | c0 => run_body
  | otherwise not_prior =>
    cases baseType with
    | INT => exact absurd Test.is_numericPrior.c0 not_prior
    | BOOL => run_body

-- ============================================================
-- A definition with recursion: `Type_eq`
-- ============================================================

mutual

/-- When `Type_eq: t ~~ t'` holds as a relation, its request runs to a result. -/
theorem type_eq_runs {t t' : Test.type} (holds : Test.Type_eq t t') :
    Runs (body (Exec.Req.Test (Exec.Req_Test.Type_eq t t'))) (some ()) := by
  show RunsO (Exec.Test_Type_eq call t t') (some ())
  unfold Exec.Test_Type_eq
  match holds with
  | .base (baseType := baseType) same =>
    subst same
    have := baseType_beq_self baseType
    run_body
  | .tuple same_length elements =>
    have := type_eq_list_runs elements
    run_body

/-- The same for the list of element types that leanprep split out of `Type_eq`. -/
theorem type_eq_list_runs {ts ts' : List Test.type} (holds : LeanPrep.Type_eq_list ts ts') :
    Runs (body (Exec.Req.LeanPrep (Exec.Req_LeanPrep.Type_eq_list ts ts'))) (some ()) := by
  show RunsO (Exec.LeanPrep_Type_eq_list call ts ts') (some ())
  unfold Exec.LeanPrep_Type_eq_list
  match holds with
  | .nil => run_body
  | .cons head tail =>
    have := type_eq_runs head
    have := type_eq_list_runs tail
    run_body

end

-- ============================================================
-- The other direction: when the relation does not hold, the body fails
-- ============================================================

mutual

/-- When `Type_eq: t ~~ t'` does not hold, its request runs to a failure: it does not go on for ever. -/
theorem type_eq_fails : (t t' : Test.type) → ¬ Test.Type_eq t t' →
    Runs (body (Exec.Req.Test (Exec.Req_Test.Type_eq t t'))) none
  | .BASETYPE baseType, .BASETYPE baseType', not_eq => by
    show RunsO (Exec.Test_Type_eq call (.BASETYPE baseType) (.BASETYPE baseType')) none
    unfold Exec.Test_Type_eq
    have := baseType_beq_false (fun same => not_eq (.base same))
    run_body
  | .BASETYPE baseType, .TUPLE ts', _ => by
    show RunsO (Exec.Test_Type_eq call (.BASETYPE baseType) (.TUPLE ts')) none
    unfold Exec.Test_Type_eq
    run_body
  | .TUPLE ts, .BASETYPE baseType', _ => by
    show RunsO (Exec.Test_Type_eq call (.TUPLE ts) (.BASETYPE baseType')) none
    unfold Exec.Test_Type_eq
    run_body
  | .TUPLE ts, .TUPLE ts', not_eq => by
    show RunsO (Exec.Test_Type_eq call (.TUPLE ts) (.TUPLE ts')) none
    unfold Exec.Test_Type_eq
    by_cases same_length : ts.length = ts'.length
    · have := type_eq_list_fails ts ts' (fun elements => not_eq (.tuple same_length elements))
      run_body
    · run_body

/-- The same for the list of element types. -/
theorem type_eq_list_fails : (ts ts' : List Test.type) → ¬ LeanPrep.Type_eq_list ts ts' →
    Runs (body (Exec.Req.LeanPrep (Exec.Req_LeanPrep.Type_eq_list ts ts'))) none
  | [], [], not_eq => absurd .nil not_eq
  | [], t' :: ts', _ => by
    show RunsO (Exec.LeanPrep_Type_eq_list call [] (t' :: ts')) none
    unfold Exec.LeanPrep_Type_eq_list
    run_body
  | t :: ts, [], _ => by
    show RunsO (Exec.LeanPrep_Type_eq_list call (t :: ts) []) none
    unfold Exec.LeanPrep_Type_eq_list
    run_body
  | t :: ts, t' :: ts', not_eq => by
    show RunsO (Exec.LeanPrep_Type_eq_list call (t :: ts) (t' :: ts')) none
    unfold Exec.LeanPrep_Type_eq_list
    by_cases head : Test.Type_eq t t'
    · have := type_eq_runs head
      have := type_eq_list_fails ts ts' (fun tail => not_eq (.cons head tail))
      run_body
    · have := type_eq_fails t t' head
      run_body

end

-- ============================================================
-- A relation with a negative premise and an otherwise clause: `Cast`
-- ============================================================

/-- The check `(castResult matches OK)*` of the body, as a statement about the list. -/
theorem all_ok_iff (castResults : List Test.castResult) :
    List.all (List.map (fun castResult => castResult matches Test.castResult.OK) castResults) id
        = true ↔
      ∀ castResult, castResult ∈ castResults → castResult = Test.castResult.OK := by
  induction castResults with
  | nil => simp
  | cons castResult rest ih => cases castResult <;> simp_all

mutual

/-- A cast that holds without the otherwise clause of `$Cast_neq` runs to its result. -/
theorem castOk_runs {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.CastOk t_a t_b castResult) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.Cast t_a t_b))) (some castResult) := by
  show RunsO (Exec.Test_Cast call t_a t_b) (some castResult)
  unfold Exec.Test_Cast
  match holds with
  | .equal eq =>
    have := type_eq_runs eq
    run_body
  | .not_equal not_eq neq =>
    -- the premise `¬ Type_eq` is used through the other direction: the attempt fails
    have := type_eq_fails _ _ not_eq
    have := cast_neqOk_runs neq
    run_body

theorem cast_neqOk_runs {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.Cast_neqOk t_a t_b castResult) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.Cast_neq t_a t_b))) (some castResult) := by
  show RunsO (Exec.Test_Cast_neq call t_a t_b) (some castResult)
  unfold Exec.Test_Cast_neq
  match holds with
  | .widen => run_body
  | .tuple same_length elements all_ok =>
    have := cast_listOk_runs elements
    have := (all_ok_iff _).2 all_ok
    run_body

theorem cast_listOk_runs {ts ts' : List Test.type} {castResults : List Test.castResult}
    (holds : LeanPrep.Cast_listOk ts ts' castResults) :
    Runs (body (Exec.Req.LeanPrep (Exec.Req_LeanPrep.Cast_list ts ts'))) (some castResults) := by
  show RunsO (Exec.LeanPrep_Cast_list call ts ts') (some castResults)
  unfold Exec.LeanPrep_Cast_list
  match holds with
  | .nil => run_body
  | .cons head tail =>
    have := castOk_runs head
    have := cast_listOk_runs tail
    run_body

end

/--
The body of `Cast` always runs to a result, given that `$Cast_neq` runs to
`FAIL` when none of its ordinary clauses applies. The result is `OK` only
when the relation holds.
-/
theorem cast_total (t_a t_b : Test.type)
    (neq_fail : (¬ ∃ castResult, Test.Cast_neqOk t_a t_b castResult) →
      Runs (body (Exec.Req.Test (Exec.Req_Test.Cast_neq t_a t_b))) (some Test.castResult.FAIL)) :
    ∃ castResult, Runs (body (Exec.Req.Test (Exec.Req_Test.Cast t_a t_b))) (some castResult) ∧
      (castResult = Test.castResult.OK → Test.CastOk t_a t_b Test.castResult.OK) := by
  by_cases eq : Test.Type_eq t_a t_b
  · exact ⟨.OK, castOk_runs (.equal eq), fun _ => .equal eq⟩
  · by_cases ok : ∃ castResult, Test.Cast_neqOk t_a t_b castResult
    · obtain ⟨castResult, neq⟩ := ok
      exact ⟨castResult, castOk_runs (.not_equal eq neq), fun is_ok => is_ok ▸ .not_equal eq neq⟩
    · refine ⟨.FAIL, ?_, fun is_ok => by cases is_ok⟩
      show RunsO (Exec.Test_Cast call t_a t_b) (some .FAIL)
      unfold Exec.Test_Cast
      have := type_eq_fails _ _ eq
      have := neq_fail ok
      run_body

mutual

/-- When no ordinary clause of `$Cast_neq` applies, its body runs to `FAIL`. -/
theorem cast_neq_fail : (t_a t_b : Test.type) →
    (¬ ∃ castResult, Test.Cast_neqOk t_a t_b castResult) →
    Runs (body (Exec.Req.Test (Exec.Req_Test.Cast_neq t_a t_b))) (some Test.castResult.FAIL)
  | .BASETYPE baseType, .BASETYPE baseType', none_applies => by
    show RunsO (Exec.Test_Cast_neq call (.BASETYPE baseType) (.BASETYPE baseType')) (some .FAIL)
    unfold Exec.Test_Cast_neq
    cases baseType <;> cases baseType' <;> first | run_body | exact absurd ⟨_, .widen⟩ none_applies
  | .BASETYPE baseType, .TUPLE ts', _ => by
    show RunsO (Exec.Test_Cast_neq call (.BASETYPE baseType) (.TUPLE ts')) (some .FAIL)
    unfold Exec.Test_Cast_neq
    cases baseType <;> run_body
  | .TUPLE ts, .BASETYPE baseType', _ => by
    show RunsO (Exec.Test_Cast_neq call (.TUPLE ts) (.BASETYPE baseType')) (some .FAIL)
    unfold Exec.Test_Cast_neq
    run_body
  | .TUPLE ts, .TUPLE ts', none_applies => by
    show RunsO (Exec.Test_Cast_neq call (.TUPLE ts) (.TUPLE ts')) (some .FAIL)
    unfold Exec.Test_Cast_neq
    by_cases same_length : ts.length = ts'.length
    · obtain ⟨castResults, runs, ok_of⟩ := cast_list_total ts ts' same_length
      have not_all : ¬ ∀ castResult, castResult ∈ castResults → castResult = Test.castResult.OK :=
        fun all_ok => none_applies ⟨.OK, .tuple same_length (ok_of all_ok) all_ok⟩
      have check_fails : List.all (List.map (fun castResult =>
          castResult matches Test.castResult.OK) castResults) id = false := by
        rw [← Bool.not_eq_true, all_ok_iff]
        exact not_all
      run_body
    · run_body

/-- The body of the list of casts runs to a list of results on lists of the same length. -/
theorem cast_list_total : (ts ts' : List Test.type) → ts.length = ts'.length →
    ∃ castResults,
      Runs (body (Exec.Req.LeanPrep (Exec.Req_LeanPrep.Cast_list ts ts'))) (some castResults) ∧
      ((∀ castResult, castResult ∈ castResults → castResult = Test.castResult.OK) →
        LeanPrep.Cast_listOk ts ts' castResults)
  | [], [], _ => ⟨[], cast_listOk_runs .nil, fun _ => .nil⟩
  | [], t' :: ts', same_length => by simp at same_length
  | t :: ts, [], same_length => by simp at same_length
  | t :: ts, t' :: ts', same_length => by
    obtain ⟨castResult, head_runs, head_ok⟩ := cast_total t t' (cast_neq_fail t t')
    obtain ⟨castResults, tail_runs, tail_ok⟩ := cast_list_total ts ts' (by simpa using same_length)
    refine ⟨castResult :: castResults, ?_, fun all_ok => ?_⟩
    · show RunsO (Exec.LeanPrep_Cast_list call (t :: ts) (t' :: ts')) (some (castResult :: castResults))
      unfold Exec.LeanPrep_Cast_list
      run_body
    · have is_ok : castResult = Test.castResult.OK := all_ok castResult (by simp)
      subst is_ok
      exact .cons (head_ok rfl) (tail_ok (fun other member => all_ok other (by simp [member])))

end

/-- When `$Cast_neq(t_a, t_b) = r` holds as a relation, its request runs to `r`. -/
theorem cast_neq_runs {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.Cast_neq t_a t_b castResult) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.Cast_neq t_a t_b))) (some castResult) := by
  cases holds with
  | ok applies => exact cast_neqOk_runs applies
  | fail none_applies => exact cast_neq_fail _ _ none_applies

/-- When `Cast: t_a ~> t_b : r` holds as a relation, its request runs to `r`. -/
theorem cast_runs {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.Cast t_a t_b castResult) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.Cast t_a t_b))) (some castResult) := by
  cases holds with
  | equal eq => exact castOk_runs (.equal eq)
  | not_equal not_eq neq =>
    show RunsO (Exec.Test_Cast call t_a t_b) (some castResult)
    unfold Exec.Test_Cast
    have := type_eq_fails _ _ not_eq
    have := cast_neq_runs neq
    run_body

-- ============================================================
-- A definition with a result: `$width`
-- ============================================================

mutual

/-- When `$width(t) = n` holds as a relation, its request runs to `n`. -/
theorem width_runs {t : Test.type} {n : Nat} (holds : Test.width t n) :
    Runs (body (Exec.Req.Test (Exec.Req_Test.width t))) (some n) := by
  show RunsO (Exec.Test_width call t) (some n)
  unfold Exec.Test_width
  match holds with
  | .c0 => run_body
  | .c1 => run_body
  | .c2 elements =>
    have := width_list_runs elements
    run_body

/-- The same for the list of widths that leanprep split out of `$width`. -/
theorem width_list_runs {ts : List Test.type} {ns : List Nat} (holds : LeanPrep.width_list ts ns) :
    Runs (body (Exec.Req.LeanPrep (Exec.Req_LeanPrep.width_list ts))) (some ns) := by
  show RunsO (Exec.LeanPrep_width_list call ts) (some ns)
  unfold Exec.LeanPrep_width_list
  match holds with
  | .c0 => run_body
  | .c1 head tail =>
    have := width_runs head
    have := width_list_runs tail
    run_body

end

-- ============================================================
-- The same theorems on the closed tree
-- ============================================================

/-- A request whose body runs to a result is a closed tree that returns it. -/
theorem returns_of_runs {A : Type} {req : Exec.Req A} {result : Option A}
    (runs : Runs (body req) result) : Returns (tree req) result :=
  runs.returns

theorem is_numeric_returns {baseType : Test.baseType} {result : Bool}
    (holds : Test.is_numeric baseType result) :
    Returns (tree (Exec.Req.Test (Exec.Req_Test.is_numeric baseType))) (some result) :=
  returns_of_runs (is_numeric_runs holds)

theorem type_eq_returns {t t' : Test.type} (holds : Test.Type_eq t t') :
    Returns (tree (Exec.Req.Test (Exec.Req_Test.Type_eq t t'))) (some ()) :=
  returns_of_runs (type_eq_runs holds)

theorem width_returns {t : Test.type} {n : Nat} (holds : Test.width t n) :
    Returns (tree (Exec.Req.Test (Exec.Req_Test.width t))) (some n) :=
  returns_of_runs (width_runs holds)

theorem cast_returns {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.Cast t_a t_b castResult) :
    Returns (tree (Exec.Req.Test (Exec.Req_Test.Cast t_a t_b))) (some castResult) :=
  returns_of_runs (cast_runs holds)

-- ============================================================
-- Never stuck: a property that an endless tree can have
-- ============================================================

/--
One layer of "never stuck". A tree that ends has a result, not a failure;
a tree that goes on does so into trees taken from `rec`.
-/
inductive NeverStuckF {E : Type → Type 1} {A : Type} (rec : itree E (Option A) → Prop) :
    itree E (Option A) → Prop where
  | ret (value : A) : NeverStuckF rec (Ret (some value))
  | tau {tr : itree E (Option A)} : rec tr → NeverStuckF rec (Tau tr)
  | vis {X : Type} (ev : E X) (k : X → itree E (Option A)) :
      (∀ answer, rec (k answer)) → NeverStuckF rec (Vis ev k)

theorem NeverStuckF.mono {E : Type → Type 1} {A : Type} :
    Paco.Monotone1 (NeverStuckF (E := E) (A := A)) := by
  intro tr rec rec' layer le
  cases layer with
  | ret value => exact NeverStuckF.ret value
  | tau inner => exact NeverStuckF.tau (le _ inner)
  | vis ev k inner => exact NeverStuckF.vis ev k (fun answer => le _ (inner answer))

/--
The tree never reaches a failure, whatever the host answers. It is the
greatest property closed under `NeverStuckF`, so a tree that never ends
has it as well.
-/
def NeverStuck {E : Type → Type 1} {A : Type} (tr : itree E (Option A)) : Prop :=
  Paco.paco1 NeverStuckF Paco.Bot1 tr

/-- A tree that returns a result is never stuck. -/
theorem NeverStuck.of_returns {E : Type → Type 1} {A : Type} {tr : itree E (Option A)} {value : A}
    (returns : Returns tr (some value)) : NeverStuck tr := by
  generalize some_value : some value = result at returns
  induction returns with
  | ret result =>
    subst some_value
    exact Paco.paco1_fold _ _ _ (NeverStuckF.ret value)
  | tau _ ih => exact Paco.paco1_fold _ _ _ (NeverStuckF.tau (Or.inl (ih some_value)))

/-- A tree that returns a failure is stuck. -/
theorem NeverStuck.not_of_returns_none {E : Type → Type 1} {A : Type} {tr : itree E (Option A)}
    (returns : Returns tr none) : ¬ NeverStuck tr := by
  generalize is_none : (none : Option A) = result at returns
  induction returns with
  | ret result =>
    subst is_none
    intro never
    have layer := Paco.paco1_unfold _ NeverStuckF.mono _ _ never
    generalize same : (Ret none : itree E (Option A)) = tr at layer
    cases layer with
    | ret value => simpa [observe_ret] using congrArg observe same
    | tau _ => simpa [observe_ret, observe_tau] using congrArg observe same
    | vis ev k _ => simpa [observe_ret, observe_vis] using congrArg observe same
  | @tau inner _ _ ih =>
    intro never
    have layer := Paco.paco1_unfold _ NeverStuckF.mono _ _ never
    generalize same : Tau inner = tr at layer
    cases layer with
    | ret value => simpa [observe_ret, observe_tau] using congrArg observe same
    | @tau inner' rest =>
      have same_inner : inner = inner' := by
        simpa [observe_tau] using congrArg observe same
      subst same_inner
      cases rest with
      | inl never_inner => exact ih is_none never_inner
      | inr bottom => exact bottom
    | vis ev k _ => simpa [observe_tau, observe_vis] using congrArg observe same

/-- The tree that only takes silent steps, for ever. -/
def spin {E : Type → Type 1} {A : Type} : itree E (Option A) :=
  ITree.iter (fun (_ : Unit) => Ret (Sum.inl ())) ()

theorem spin_eq {E : Type → Type 1} {A : Type} :
    (spin : itree E (Option A)) = Tau spin := by
  conv => lhs; unfold spin; rw [unfold_iter, bind_ret_l]
  rfl

/-- An endless tree is never stuck: the proof uses itself after one step. -/
theorem spin_never_stuck {E : Type → Type 1} {A : Type} :
    NeverStuck (spin : itree E (Option A)) := by
  apply Paco.paco1_acc NeverStuckF (fun tr => tr = spin) Paco.Bot1 _ _ rfl
  intro rec _ again tr is_spin
  subst is_spin
  apply Paco.paco1_fold
  rw [spin_eq]
  exact NeverStuckF.tau (Or.inr (again _ rfl))

/--
An alternative whose first part never ends is never stuck, whatever the
second part is: nothing has to be shown about the first part ending.
-/
theorem orElse_spin_never_stuck {E : Type → Type 1} {A : Type} (y : OptionT (itree E) A) :
    NeverStuck ((OptionT.mk spin <|> y).run) := by
  rw [OptionT.run_orElse]
  show NeverStuck (ITree.bind spin (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : itree E (Option A)))))
  generalize (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : itree E (Option A)))) = k
  apply Paco.paco1_acc NeverStuckF (fun tr => tr = ITree.bind spin k) Paco.Bot1 _ _ rfl
  intro rec _ again tr is_spin
  subst is_spin
  apply Paco.paco1_fold
  rw [spin_eq, bind_tau]
  exact NeverStuckF.tau (Or.inr (again _ rfl))

/-- A request whose relation holds is a tree that is never stuck. -/
theorem type_eq_never_stuck {t t' : Test.type} (holds : Test.Type_eq t t') :
    NeverStuck (tree (Exec.Req.Test (Exec.Req_Test.Type_eq t t'))) :=
  NeverStuck.of_returns (type_eq_returns holds)

theorem width_never_stuck {t : Test.type} {n : Nat} (holds : Test.width t n) :
    NeverStuck (tree (Exec.Req.Test (Exec.Req_Test.width t))) :=
  NeverStuck.of_returns (width_returns holds)

theorem cast_never_stuck {t_a t_b : Test.type} {castResult : Test.castResult}
    (holds : Test.Cast t_a t_b castResult) :
    NeverStuck (tree (Exec.Req.Test (Exec.Req_Test.Cast t_a t_b))) :=
  NeverStuck.of_returns (cast_returns holds)

/-- A request that no rule accepts is stuck: `bool` and `int` are not equal types. -/
theorem type_eq_bool_int_stuck :
    ¬ NeverStuck (tree (Exec.Req.Test (Exec.Req_Test.Type_eq
      (Test.type.BASETYPE Test.baseType.BOOL) (Test.type.BASETYPE Test.baseType.INT)))) := by
  apply NeverStuck.not_of_returns_none
  apply returns_of_runs
  show RunsO (Exec.Test_Type_eq call (Test.type.BASETYPE Test.baseType.BOOL)
    (Test.type.BASETYPE Test.baseType.INT)) none
  unfold Exec.Test_Type_eq
  run_body

end MiniProof
