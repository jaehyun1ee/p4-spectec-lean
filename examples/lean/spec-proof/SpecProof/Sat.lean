/-
What a tree may end with: the property a soundness proof is about, and
the rules that carry it through the shapes of a generated body. Written
by hand; the same text as the proof of the small language of
`examples/lean/loop`, for any request type.

  `SatO post tr`  an open tree, with `call` events: when it ends, its
                  result satisfies `post`, given that every `call`
                  answers within the contract `Post` of its request
  `Sat post tr`   the same for a closed tree, with host events only

Both are greatest fixed points, defined with Paco, so a tree that never
ends has them. `SatO.close` carries `SatO` over to the closed tree once
every body is shown to keep the contract of its request.
-/
import SpecProof.Tree
import SpecTec.Exec

open itreeS

namespace SpecProof

variable {Req : Type → Type 1} {body : Bodies Req}

-- ============================================================
-- Taking a tree apart
-- ============================================================

theorem observe_ret {E : Type → Type 1} {R : Type} (value : R) :
    observe (Ret value : itree E R) = itreeF.RetF value := observe_go _

theorem observe_tau {E : Type → Type 1} {R : Type} (tr : itree E R) :
    observe (Tau tr) = itreeF.TauF tr := observe_go _

theorem observe_vis {E : Type → Type 1} {R X : Type} (ev : E X) (k : X → itree E R) :
    observe (Vis ev k) = itreeF.VisF ev k := observe_go _

/-- One step of `SpecProof.unfold`, stated on the observed tree. -/
theorem unfold_eq {R : Type} (tr : Open Req R) :
    unfold (answer body) tr =
      ITree.bind
        (match observe tr with
          | itreeF.RetF value => (Ret (Sum.inr value) : itree (HostE Req) (_ ⊕ R))
          | itreeF.TauF tr' => Ret (Sum.inl tr')
          | itreeF.VisF (sum1.inl1 ev) k => Ret (Sum.inl (ITree.bind (answer body ev) k))
          | itreeF.VisF (sum1.inr1 ev) k => Vis ev (fun x => Ret (Sum.inl (k x))))
        (fun lr => ITree.on_left lr (fun tr' => Tau (unfold (answer body) tr'))) := by
  unfold unfold
  rw [unfold_iter]
  rfl

/-- Closing a finished tree gives its value. -/
theorem unfold_ret {R : Type} (value : R) :
    unfold (answer body) (Ret value : Open Req R) = Ret value := by
  rw [unfold_eq, observe_ret, bind_ret_l]
  rfl

/-- Closing passes a silent step through. -/
theorem unfold_tau {R : Type} (tr : Open Req R) :
    unfold (answer body) (Tau tr) = Tau (unfold (answer body) tr) := by
  rw [unfold_eq, observe_tau, bind_ret_l]
  rfl

/-- Closing answers a `call` event with the body of its request, after one silent step. -/
theorem unfold_call {R A : Type} (req : Req A) (k : Option A → Open Req R) :
    unfold (answer body) (Vis (inl1 (CallE.call req)) k) = Tau (unfold (answer body) (ITree.bind (body req) k)) := by
  rw [unfold_eq, observe_vis]
  exact bind_ret_l _ _

/-- Closing keeps a host event, with one silent step after its answer. -/
theorem unfold_host {R A : Type} (req : Req A) (k : Option A → Open Req R) :
    unfold (answer body) (Vis (inr1 (HostE.host req)) k) =
      Vis (HostE.host req) (fun x => Tau (unfold (answer body) (k x))) := by
  rw [unfold_eq, observe_vis]
  show ITree.bind (Vis (HostE.host req) (fun x => Ret (Sum.inl (k x)))) _ = _
  rw [bind_vis]
  congr 1
  funext x
  exact bind_ret_l _ _

-- ============================================================
-- What a tree may end with
-- ============================================================

/-- What is assumed of an answer: one predicate per request. -/
abbrev Contract (Req : Type → Type 1) := {A : Type} → Req A → Option A → Prop

section Sat

variable (HostOk Post : Contract Req)

/--
One layer of `SatO`. A tree that ends does so within `post`; a `call`
goes on for every answer its contract allows, and a host event for every
answer the host may give.
-/
inductive SatOF {R : Type} (post : R → Prop) (rec : Open Req R → Prop) : Open Req R → Prop where
  | ret (value : R) : post value → SatOF post rec (Ret value)
  | tau {tr : Open Req R} : rec tr → SatOF post rec (Tau tr)
  | call {A : Type} (req : Req A) (k : Option A → Open Req R) :
      (∀ result, Post req result → rec (k result)) →
      SatOF post rec (Vis (inl1 (CallE.call req)) k)
  | host {A : Type} (req : Req A) (k : Option A → Open Req R) :
      (∀ result, HostOk req result → rec (k result)) →
      SatOF post rec (Vis (inr1 (HostE.host req)) k)

theorem SatOF.mono {R : Type} (post : R → Prop) :
    Paco.Monotone1 (SatOF HostOk Post post) := by
  intro tr rec rec' layer le
  cases layer with
  | ret value holds => exact SatOF.ret value holds
  | tau inner => exact SatOF.tau (le _ inner)
  | call req k inner => exact SatOF.call req k (fun result ok => le _ (inner result ok))
  | host req k inner => exact SatOF.host req k (fun result ok => le _ (inner result ok))

/-- An open tree ends, if it ends, within `post`. -/
def SatO {R : Type} (post : R → Prop) (tr : Open Req R) : Prop :=
  Paco.paco1 (SatOF HostOk Post post) Paco.Bot1 tr

/-- One layer of `Sat`: the same without `call` events. -/
inductive SatF {R : Type} (post : R → Prop) (rec : itree (HostE Req) R → Prop) : itree (HostE Req) R → Prop where
  | ret (value : R) : post value → SatF post rec (Ret value)
  | tau {tr : itree (HostE Req) R} : rec tr → SatF post rec (Tau tr)
  | host {A : Type} (req : Req A) (k : Option A → itree (HostE Req) R) :
      (∀ result, HostOk req result → rec (k result)) →
      SatF post rec (Vis (HostE.host req) k)

theorem SatF.mono {R : Type} (post : R → Prop) :
    Paco.Monotone1 (SatF HostOk post) := by
  intro tr rec rec' layer le
  cases layer with
  | ret value holds => exact SatF.ret value holds
  | tau inner => exact SatF.tau (le _ inner)
  | host req k inner => exact SatF.host req k (fun result ok => le _ (inner result ok))

/-- A closed tree ends, if it ends, within `post`, whatever the host answers within `HostOk`. -/
def Sat {R : Type} (post : R → Prop) (tr : itree (HostE Req) R) : Prop :=
  Paco.paco1 (SatF HostOk post) Paco.Bot1 tr

variable {HostOk Post}

/-- A tree with the property is one layer over trees with the property. -/
theorem SatO.layer {R : Type} {post : R → Prop} {tr : Open Req R} (sat : SatO HostOk Post post tr) :
    SatOF HostOk Post post (SatO HostOk Post post) tr :=
  SatOF.mono HostOk Post post _ _ _ (Paco.paco1_unfold _ (SatOF.mono HostOk Post post) _ _ sat)
    (fun _ either => either.elim id False.elim)

theorem SatO.fold {R : Type} {post : R → Prop} {tr : Open Req R}
    (layer : SatOF HostOk Post post (SatO HostOk Post post) tr) : SatO HostOk Post post tr :=
  Paco.paco1_fold _ _ _ (SatOF.mono HostOk Post post _ _ _ layer (fun _ sat => Or.inl sat))

/--
Coinduction: a set of trees, each one layer over trees of the set or
trees with the property, is within the property.
-/
theorem SatO.coind {R : Type} {post : R → Prop} (inv : Open Req R → Prop)
    (step : ∀ tr, inv tr →
      SatOF HostOk Post post (fun tr' => inv tr' ∨ SatO HostOk Post post tr') tr)
    {tr : Open Req R} (holds : inv tr) : SatO HostOk Post post tr := by
  apply Paco.paco1_acc (SatOF HostOk Post post) inv Paco.Bot1 _ _ holds
  intro rec _ again tr' holds'
  apply Paco.paco1_fold
  refine SatOF.mono HostOk Post post _ _ _ (step tr' holds') ?_
  intro tr'' either
  cases either with
  | inl in_inv => exact Or.inr (again _ in_inv)
  | inr sat => exact Or.inl (Paco.paco1_mon _ _ _ _ sat (fun _ bottom => False.elim bottom))

theorem Sat.fold {R : Type} {post : R → Prop} {tr : itree (HostE Req) R}
    (layer : SatF HostOk post (Sat HostOk post) tr) : Sat HostOk post tr :=
  Paco.paco1_fold _ _ _ (SatF.mono HostOk post _ _ _ layer (fun _ sat => Or.inl sat))

theorem Sat.coind {R : Type} {post : R → Prop} (inv : itree (HostE Req) R → Prop)
    (step : ∀ tr, inv tr → SatF HostOk post (fun tr' => inv tr' ∨ Sat HostOk post tr') tr)
    {tr : itree (HostE Req) R} (holds : inv tr) : Sat HostOk post tr := by
  apply Paco.paco1_acc (SatF HostOk post) inv Paco.Bot1 _ _ holds
  intro rec _ again tr' holds'
  apply Paco.paco1_fold
  refine SatF.mono HostOk post _ _ _ (step tr' holds') ?_
  intro tr'' either
  cases either with
  | inl in_inv => exact Or.inr (again _ in_inv)
  | inr sat => exact Or.inl (Paco.paco1_mon _ _ _ _ sat (fun _ bottom => False.elim bottom))

/-- A weaker property of the result follows. -/
theorem SatO.weaken {R : Type} {post post' : R → Prop} {tr : Open Req R}
    (sat : SatO HostOk Post post tr) (le : ∀ value, post value → post' value) :
    SatO HostOk Post post' tr := by
  apply SatO.coind (fun tr => SatO HostOk Post post tr) _ sat
  intro tr sat
  cases sat.layer with
  | ret value holds => exact SatOF.ret value (le _ holds)
  | tau inner => exact SatOF.tau (Or.inl inner)
  | call req k inner => exact SatOF.call req k (fun result ok => Or.inl (inner result ok))
  | host req k inner => exact SatOF.host req k (fun result ok => Or.inl (inner result ok))

/-- Every tree ends, if it ends, with some result. -/
theorem SatO.any {R : Type} {post : R → Prop} (all : ∀ value, post value) (tr : Open Req R) :
    SatO HostOk Post post tr := by
  apply SatO.coind (fun _ => True) _ trivial
  intro tr _
  rw [itree_eta tr]
  cases observe tr with
  | RetF value => exact SatOF.ret value (all value)
  | TauF tr' => exact SatOF.tau (Or.inl trivial)
  | VisF ev k =>
    cases ev with
    | inl1 ev => cases ev with | call req => exact SatOF.call req k (fun _ _ => Or.inl trivial)
    | inr1 ev => cases ev with | host req => exact SatOF.host req k (fun _ _ => Or.inl trivial)

/-- Sequencing: the first tree ends within `mid`, and from there the rest ends within `post`. -/
theorem SatO.bind {R S : Type} {mid : R → Prop} {post : S → Prop} {tr : Open Req R} {k : R → Open Req S}
    (first : SatO HostOk Post mid tr)
    (second : ∀ value, mid value → SatO HostOk Post post (k value)) :
    SatO HostOk Post post (ITree.bind tr k) := by
  apply SatO.coind (fun tr' => ∃ tr, tr' = ITree.bind tr k ∧ SatO HostOk Post mid tr) _
    ⟨tr, rfl, first⟩
  intro tr' ⟨tr, is_bind, first⟩
  subst is_bind
  cases first.layer with
  | ret value holds =>
    rw [bind_ret_l]
    exact SatOF.mono HostOk Post post _ _ _ (second value holds).layer (fun _ sat => Or.inr sat)
  | tau inner =>
    rw [bind_tau]
    exact SatOF.tau (Or.inl ⟨_, rfl, inner⟩)
  | call req k' inner =>
    rw [bind_vis]
    exact SatOF.call req _ (fun result ok => Or.inl ⟨_, rfl, inner result ok⟩)
  | host req k' inner =>
    rw [bind_vis]
    exact SatOF.host req _ (fun result ok => Or.inl ⟨_, rfl, inner result ok⟩)

/--
Closing: when every body keeps the contract of its request, an open tree
with the property closes to a tree with the property.
-/
theorem SatO.close
    (body_keeps : ∀ {A : Type} (req : Req A), SatO HostOk Post (Post req) (body req))
    {R : Type} {post : R → Prop} {tr : Open Req R} (sat : SatO HostOk Post post tr) :
    Sat HostOk post (unfold (answer body) tr) := by
  apply Sat.coind (fun tr' => ∃ tr,
    (tr' = unfold (answer body) tr ∨ tr' = Tau (unfold (answer body) tr)) ∧ SatO HostOk Post post tr) _
    ⟨tr, Or.inl rfl, sat⟩
  intro tr' ⟨tr, is_closed, sat⟩
  cases is_closed with
  | inr after_step =>
    subst after_step
    exact SatF.tau (Or.inl ⟨tr, Or.inl rfl, sat⟩)
  | inl is_closed =>
    subst is_closed
    cases sat.layer with
    | ret value holds =>
      rw [unfold_ret]
      exact SatF.ret value holds
    | tau inner =>
      rw [unfold_tau]
      exact SatF.tau (Or.inl ⟨_, Or.inl rfl, inner⟩)
    | call req k inner =>
      rw [unfold_call]
      exact SatF.tau (Or.inl ⟨_, Or.inl rfl, SatO.bind (body_keeps req) inner⟩)
    | host req k inner =>
      rw [unfold_host]
      exact SatF.host req _ (fun result ok => Or.inl ⟨_, Or.inr rfl, inner result ok⟩)

end Sat

-- ============================================================
-- Rules for the shapes of a generated body
-- ============================================================

/-- How a body asks for another definition: the `call` argument given by `SpecProof.body`. -/
def call {A : Type} (req : Req A) : OptionT (Open Req) A :=
  OptionT.mk (ITree.trigger _ (inl1 (CallE.call req)))

/-- How a body asks the host: the `host` argument given by `SpecProof.body`. -/
def host {A : Type} (req : Req A) : OptionT (Open Req) A :=
  OptionT.mk (ITree.trigger _ (inr1 (HostE.host req)))

/-- A body in `OptionT` ends, if it ends, within `post`; `none` is failure. -/
def Holds (HostOk Post : Contract Req) {A : Type} (x : OptionT (Open Req) A) (post : Option A → Prop) : Prop :=
  SatO HostOk Post post x.run

namespace Holds

variable {HostOk Post : Contract Req}

theorem pure {A : Type} {value : A} {post : Option A → Prop} (holds : post (some value)) :
    Holds HostOk Post (Pure.pure value) post :=
  SatO.fold (SatOF.ret _ holds)

theorem failure {A : Type} {post : Option A → Prop} (holds : post none) :
    Holds HostOk Post (failure : OptionT (Open Req) A) post :=
  SatO.fold (SatOF.ret _ holds)

/-- The first part ends with a value from which the rest holds, or with a failure that `post` allows. -/
theorem bind {A B : Type} {x : OptionT (Open Req) A} {f : A → OptionT (Open Req) B} {post : Option B → Prop}
    (first : Holds HostOk Post x
      (fun o => Option.elim o (post none) (fun a => Holds HostOk Post (f a) post))) :
    Holds HostOk Post (x >>= f) post := by
  show SatO HostOk Post post (ITree.bind x.run (fun (o : Option A) =>
    (match o with | some a => (f a).run | none => (Ret none : Open Req (Option B)))))
  refine SatO.bind first (fun o holds => ?_)
  cases o with
  | none => exact SatO.fold (SatOF.ret _ holds)
  | some a => exact holds

/-- The first alternative ends with a value that `post` allows, or with a failure from which the second holds. -/
theorem orElse {A : Type} {x y : OptionT (Open Req) A} {post : Option A → Prop}
    (first : Holds HostOk Post x
      (fun o => Option.elim o (Holds HostOk Post y post) (fun a => post (some a)))) :
    Holds HostOk Post (x <|> y) post := by
  unfold Holds
  rw [OptionT.run_orElse]
  show SatO HostOk Post post (ITree.bind x.run (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : Open Req (Option A)))))
  refine SatO.bind first (fun o holds => ?_)
  cases o with
  | none => exact holds
  | some a => exact SatO.fold (SatOF.ret _ holds)

theorem check_true {cond : Bool} {post : Option Unit → Prop} (holds : cond = true)
    (rest : post (some ())) : Holds HostOk Post (SpecTec.check (m := Open Req) cond) post := by
  subst holds
  exact SatO.fold (SatOF.ret _ rest)

theorem check_false {cond : Bool} {post : Option Unit → Prop} (fails : cond = false)
    (rest : post none) : Holds HostOk Post (SpecTec.check (m := Open Req) cond) post := by
  subst fails
  exact SatO.fold (SatOF.ret _ rest)

theorem check {cond : Bool} {post : Option Unit → Prop} (on_true : cond = true → post (some ()))
    (on_false : cond = false → post none) :
    Holds HostOk Post (SpecTec.check (m := Open Req) cond) post := by
  cases cond with
  | true => exact check_true rfl (on_true rfl)
  | false => exact check_false rfl (on_false rfl)

/-- `attempt` turns the result of a body, failure included, into a value. -/
theorem attempt {A : Type} {x : OptionT (Open Req) A} {post : Option (Option A) → Prop}
    (inner : Holds HostOk Post x (fun o => post (some o))) :
    Holds HostOk Post (SpecTec.attempt x) post := by
  show SatO HostOk Post post
    (ITree.bind x.run (fun (o : Option A) => (Ret (some o) : Open Req (Option (Option A)))))
  exact SatO.bind inner (fun o holds => SatO.fold (SatOF.ret _ holds))

/-- A request answers within its contract. -/
theorem call {A : Type} {req : Req A} {post : Option A → Prop}
    (rest : ∀ result, Post req result → post result) :
    Holds HostOk Post (SpecProof.call req) post :=
  SatO.fold (SatOF.call req _ (fun result ok => SatO.fold (SatOF.ret _ (rest result ok))))

/-- The host answers within what is assumed of it. -/
theorem host {A : Type} {req : Req A} {post : Option A → Prop}
    (rest : ∀ result, HostOk req result → post result) :
    Holds HostOk Post (SpecProof.host req) post :=
  SatO.fold (SatOF.host req _ (fun result ok => SatO.fold (SatOF.ret _ (rest result ok))))

/-- A property that every result has holds of every body. -/
theorem any {A : Type} {x : OptionT (Open Req) A} {post : Option A → Prop} (all : ∀ result, post result) :
    Holds HostOk Post x post :=
  SatO.any all _

end Holds

/--
Follows a body backwards from the property wanted of its result, one rule
per line. It stops at what the rules do not decide: the property of a
final result, and `∀ result, Post req result → …` after a request, where
the proof says what the contract of the request gives.
-/
macro "run_wp" : tactic =>
  `(tactic| repeat (first
      | (with_reducible_and_instances apply Holds.pure)
      | (with_reducible_and_instances apply Holds.failure)
      | ((with_reducible_and_instances refine Holds.check_true ?_ ?_); focus (first | rfl | assumption))
      | ((with_reducible_and_instances refine Holds.check_false ?_ ?_); focus (first | rfl | assumption))
      | (with_reducible_and_instances refine Holds.check (fun _ => ?_) (fun _ => ?_))
      | (with_reducible_and_instances apply Holds.attempt)
      | (with_reducible_and_instances apply Holds.call)
      | (with_reducible_and_instances apply Holds.bind)
      | (with_reducible_and_instances apply Holds.orElse)
      | (simp (config := { decide := true }) only [↓reduceIte, Option.elim_some, Option.elim_none,
          Option.isSome_some, Option.isSome_none, Bool.false_eq_true])))

end SpecProof
