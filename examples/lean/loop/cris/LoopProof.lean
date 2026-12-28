/-
Soundness of the small language of `Loop.spectec`, over its generated
definitions. Written by hand.

A statement of the language may run for ever, so "the tree ends with this
value" cannot be the property. The property here is about what a tree may
end with, and a tree that never ends has it:

  `SatO post tr`  an open tree, with `call` events: when it ends, its
                  result satisfies `post`, given that every `call`
                  answers within the contract `Post` of its request
  `Sat post tr`   the same for a closed tree, with host events only

Both are greatest fixed points, defined with Paco. `SatO.close` carries
`SatO` over to the closed tree `LoopTree.tree`, once every body is shown
to keep the contract of its request (`body_keeps`). The rules after it
follow the shapes the generator emits, read backwards from the property
wanted of the result.
-/
import LoopTree

open itreeS

namespace LoopProof

open LoopTree

-- ============================================================
-- Taking a tree apart
-- ============================================================

theorem observe_ret {E : Type → Type 1} {R : Type} (value : R) :
    observe (Ret value : itree E R) = itreeF.RetF value := observe_go _

theorem observe_tau {E : Type → Type 1} {R : Type} (tr : itree E R) :
    observe (Tau tr) = itreeF.TauF tr := observe_go _

theorem observe_vis {E : Type → Type 1} {R X : Type} (ev : E X) (k : X → itree E R) :
    observe (Vis ev k) = itreeF.VisF ev k := observe_go _

/-- One step of `LoopTree.unfold`, stated on the observed tree. -/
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

/-- Closing keeps a host event, with one silent step after its answer. -/
theorem unfold_host {R A : Type} (req : Exec.Req A) (k : Option A → itree (CallE +' HostE) R) :
    unfold answer (Vis (inr1 (HostE.host req)) k) =
      Vis (HostE.host req) (fun x => Tau (unfold answer (k x))) := by
  rw [unfold_eq, observe_vis]
  show ITree.bind (Vis (HostE.host req) (fun x => Ret (Sum.inl (k x)))) _ = _
  rw [bind_vis]
  congr 1
  funext x
  exact bind_ret_l _ _

-- ============================================================
-- What a tree may end with
-- ============================================================

/-- The tree monad of an open body. -/
abbrev Open := itree (CallE +' HostE)

/-- What is assumed of an answer: one predicate per request. -/
abbrev Contract := {A : Type} → Exec.Req A → Option A → Prop

section Sat

variable (HostOk Post : Contract)

/--
One layer of `SatO`. A tree that ends does so within `post`; a `call`
goes on for every answer its contract allows, and a host event for every
answer the host may give.
-/
inductive SatOF {R : Type} (post : R → Prop) (rec : Open R → Prop) : Open R → Prop where
  | ret (value : R) : post value → SatOF post rec (Ret value)
  | tau {tr : Open R} : rec tr → SatOF post rec (Tau tr)
  | call {A : Type} (req : Exec.Req A) (k : Option A → Open R) :
      (∀ result, Post req result → rec (k result)) →
      SatOF post rec (Vis (inl1 (CallE.call req)) k)
  | host {A : Type} (req : Exec.Req A) (k : Option A → Open R) :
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
def SatO {R : Type} (post : R → Prop) (tr : Open R) : Prop :=
  Paco.paco1 (SatOF HostOk Post post) Paco.Bot1 tr

/-- One layer of `Sat`: the same without `call` events. -/
inductive SatF {R : Type} (post : R → Prop) (rec : itree HostE R → Prop) : itree HostE R → Prop where
  | ret (value : R) : post value → SatF post rec (Ret value)
  | tau {tr : itree HostE R} : rec tr → SatF post rec (Tau tr)
  | host {A : Type} (req : Exec.Req A) (k : Option A → itree HostE R) :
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
def Sat {R : Type} (post : R → Prop) (tr : itree HostE R) : Prop :=
  Paco.paco1 (SatF HostOk post) Paco.Bot1 tr

variable {HostOk Post}

/-- A tree with the property is one layer over trees with the property. -/
theorem SatO.layer {R : Type} {post : R → Prop} {tr : Open R} (sat : SatO HostOk Post post tr) :
    SatOF HostOk Post post (SatO HostOk Post post) tr :=
  SatOF.mono HostOk Post post _ _ _ (Paco.paco1_unfold _ (SatOF.mono HostOk Post post) _ _ sat)
    (fun _ either => either.elim id False.elim)

theorem SatO.fold {R : Type} {post : R → Prop} {tr : Open R}
    (layer : SatOF HostOk Post post (SatO HostOk Post post) tr) : SatO HostOk Post post tr :=
  Paco.paco1_fold _ _ _ (SatOF.mono HostOk Post post _ _ _ layer (fun _ sat => Or.inl sat))

/--
Coinduction: a set of trees, each one layer over trees of the set or
trees with the property, is within the property.
-/
theorem SatO.coind {R : Type} {post : R → Prop} (inv : Open R → Prop)
    (step : ∀ tr, inv tr →
      SatOF HostOk Post post (fun tr' => inv tr' ∨ SatO HostOk Post post tr') tr)
    {tr : Open R} (holds : inv tr) : SatO HostOk Post post tr := by
  apply Paco.paco1_acc (SatOF HostOk Post post) inv Paco.Bot1 _ _ holds
  intro rec _ again tr' holds'
  apply Paco.paco1_fold
  refine SatOF.mono HostOk Post post _ _ _ (step tr' holds') ?_
  intro tr'' either
  cases either with
  | inl in_inv => exact Or.inr (again _ in_inv)
  | inr sat => exact Or.inl (Paco.paco1_mon _ _ _ _ sat (fun _ bottom => False.elim bottom))

theorem Sat.fold {R : Type} {post : R → Prop} {tr : itree HostE R}
    (layer : SatF HostOk post (Sat HostOk post) tr) : Sat HostOk post tr :=
  Paco.paco1_fold _ _ _ (SatF.mono HostOk post _ _ _ layer (fun _ sat => Or.inl sat))

theorem Sat.coind {R : Type} {post : R → Prop} (inv : itree HostE R → Prop)
    (step : ∀ tr, inv tr → SatF HostOk post (fun tr' => inv tr' ∨ Sat HostOk post tr') tr)
    {tr : itree HostE R} (holds : inv tr) : Sat HostOk post tr := by
  apply Paco.paco1_acc (SatF HostOk post) inv Paco.Bot1 _ _ holds
  intro rec _ again tr' holds'
  apply Paco.paco1_fold
  refine SatF.mono HostOk post _ _ _ (step tr' holds') ?_
  intro tr'' either
  cases either with
  | inl in_inv => exact Or.inr (again _ in_inv)
  | inr sat => exact Or.inl (Paco.paco1_mon _ _ _ _ sat (fun _ bottom => False.elim bottom))

/-- A weaker property of the result follows. -/
theorem SatO.weaken {R : Type} {post post' : R → Prop} {tr : Open R}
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
theorem SatO.any {R : Type} {post : R → Prop} (all : ∀ value, post value) (tr : Open R) :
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
theorem SatO.bind {R S : Type} {mid : R → Prop} {post : S → Prop} {tr : Open R} {k : R → Open S}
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
    (body_keeps : ∀ {A : Type} (req : Exec.Req A), SatO HostOk Post (Post req) (body req))
    {R : Type} {post : R → Prop} {tr : Open R} (sat : SatO HostOk Post post tr) :
    Sat HostOk post (unfold answer tr) := by
  apply Sat.coind (fun tr' => ∃ tr,
    (tr' = unfold answer tr ∨ tr' = Tau (unfold answer tr)) ∧ SatO HostOk Post post tr) _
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

/-- How a body asks for another definition: the `call` argument given by `LoopTree.body`. -/
def call {A : Type} (req : Exec.Req A) : OptionT Open A :=
  OptionT.mk (ITree.trigger _ (inl1 (CallE.call req)))

/-- How a body asks the host: the `host` argument given by `LoopTree.body`. -/
def host {A : Type} (req : Exec.Req A) : OptionT Open A :=
  OptionT.mk (ITree.trigger _ (inr1 (HostE.host req)))

/-- The tree of a request is its generated body, asked with `call` and `host`. -/
theorem body_eq {A : Type} (req : Exec.Req A) :
    body req = (Exec.handle (m := Open) host call req).run := rfl

/-- A body in `OptionT` ends, if it ends, within `post`; `none` is failure. -/
def Holds (HostOk Post : Contract) {A : Type} (x : OptionT Open A) (post : Option A → Prop) : Prop :=
  SatO HostOk Post post x.run

namespace Holds

variable {HostOk Post : Contract}

theorem pure {A : Type} {value : A} {post : Option A → Prop} (holds : post (some value)) :
    Holds HostOk Post (Pure.pure value) post :=
  SatO.fold (SatOF.ret _ holds)

theorem failure {A : Type} {post : Option A → Prop} (holds : post none) :
    Holds HostOk Post (failure : OptionT Open A) post :=
  SatO.fold (SatOF.ret _ holds)

/-- The first part ends with a value from which the rest holds, or with a failure that `post` allows. -/
theorem bind {A B : Type} {x : OptionT Open A} {f : A → OptionT Open B} {post : Option B → Prop}
    (first : Holds HostOk Post x
      (fun o => Option.elim o (post none) (fun a => Holds HostOk Post (f a) post))) :
    Holds HostOk Post (x >>= f) post := by
  show SatO HostOk Post post (ITree.bind x.run (fun (o : Option A) =>
    (match o with | some a => (f a).run | none => (Ret none : Open (Option B)))))
  refine SatO.bind first (fun o holds => ?_)
  cases o with
  | none => exact SatO.fold (SatOF.ret _ holds)
  | some a => exact holds

/-- The first alternative ends with a value that `post` allows, or with a failure from which the second holds. -/
theorem orElse {A : Type} {x y : OptionT Open A} {post : Option A → Prop}
    (first : Holds HostOk Post x
      (fun o => Option.elim o (Holds HostOk Post y post) (fun a => post (some a)))) :
    Holds HostOk Post (x <|> y) post := by
  unfold Holds
  rw [OptionT.run_orElse]
  show SatO HostOk Post post (ITree.bind x.run (fun (o : Option A) =>
    Option.elim o y.run (fun a => (Ret (some a) : Open (Option A)))))
  refine SatO.bind first (fun o holds => ?_)
  cases o with
  | none => exact holds
  | some a => exact SatO.fold (SatOF.ret _ holds)

theorem check_true {cond : Bool} {post : Option Unit → Prop} (holds : cond = true)
    (rest : post (some ())) : Holds HostOk Post (SpecTec.check (m := Open) cond) post := by
  subst holds
  exact SatO.fold (SatOF.ret _ rest)

theorem check_false {cond : Bool} {post : Option Unit → Prop} (fails : cond = false)
    (rest : post none) : Holds HostOk Post (SpecTec.check (m := Open) cond) post := by
  subst fails
  exact SatO.fold (SatOF.ret _ rest)

theorem check {cond : Bool} {post : Option Unit → Prop} (on_true : cond = true → post (some ()))
    (on_false : cond = false → post none) :
    Holds HostOk Post (SpecTec.check (m := Open) cond) post := by
  cases cond with
  | true => exact check_true rfl (on_true rfl)
  | false => exact check_false rfl (on_false rfl)

/-- `attempt` turns the result of a body, failure included, into a value. -/
theorem attempt {A : Type} {x : OptionT Open A} {post : Option (Option A) → Prop}
    (inner : Holds HostOk Post x (fun o => post (some o))) :
    Holds HostOk Post (SpecTec.attempt x) post := by
  show SatO HostOk Post post
    (ITree.bind x.run (fun (o : Option A) => (Ret (some o) : Open (Option (Option A)))))
  exact SatO.bind inner (fun o holds => SatO.fold (SatOF.ret _ holds))

/-- A request answers within its contract. -/
theorem call {A : Type} {req : Exec.Req A} {post : Option A → Prop}
    (rest : ∀ result, Post req result → post result) :
    Holds HostOk Post (LoopProof.call req) post :=
  SatO.fold (SatOF.call req _ (fun result ok => SatO.fold (SatOF.ret _ (rest result ok))))

/-- The host answers within what is assumed of it. -/
theorem host {A : Type} {req : Exec.Req A} {post : Option A → Prop}
    (rest : ∀ result, HostOk req result → post result) :
    Holds HostOk Post (LoopProof.host req) post :=
  SatO.fold (SatOF.host req _ (fun result ok => SatO.fold (SatOF.ret _ (rest result ok))))

/-- A property that every result has holds of every body. -/
theorem any {A : Type} {x : OptionT Open A} {post : Option A → Prop} (all : ∀ result, post result) :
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

-- ============================================================
-- The contracts of the small language
-- ============================================================

/-- A value has a type. -/
def ValOk : Loop.val → Loop.ty → Prop
  | Loop.val.BV _, Loop.ty.BOOL => True
  | Loop.val.NV _, Loop.ty.NAT => True
  | _, _ => False

/-- A typed expression evaluates, if its evaluation ends, to a value of its type. -/
def ExprPost (e : Loop.expr) (result : Option Loop.val) : Prop :=
  ∀ t, Loop.Expr_ok e t → ∃ value, result = some value ∧ ValOk value t

/-- A typed statement runs, if its run ends, without failure. -/
def StmtPost (s : Loop.stmt) (result : Option Unit) : Prop :=
  Loop.Stmt_ok s → result = some ()

/-- The host answers a read; nothing is assumed of the value it gives. -/
def HostOk : Contract := fun {A} req result =>
  match A, req, result with
  | _, Exec.Req.Loop (Exec.Req_Loop.read _), result => result.isSome = true
  | _, _, _ => True

/-- The contract of each request. -/
def Post : Contract := fun {A} req result =>
  match A, req, result with
  | _, Exec.Req.Loop (Exec.Req_Loop.read _), result => result.isSome = true
  | _, Exec.Req.Loop (Exec.Req_Loop.Eval_expr e), result => ExprPost e result
  | _, Exec.Req.Loop (Exec.Req_Loop.Eval_stmt s), result => StmtPost s result

/-- The body of `Eval_expr` keeps its contract. -/
theorem eval_expr_keeps (e : Loop.expr) :
    Holds HostOk Post (Exec.Loop_Eval_expr call e) (ExprPost e) := by
  -- an untyped expression promises nothing
  by_cases typed : ∃ t, Loop.Expr_ok e t
  case neg => exact Holds.any (fun _ t ok => absurd ⟨t, ok⟩ typed)
  obtain ⟨t, ok⟩ := typed
  cases ok with
  | lit_b | lit_n =>
    unfold Exec.Loop_Eval_expr
    run_wp
    intro t ok
    cases ok
    exact ⟨_, rfl, trivial⟩
  | read =>
    unfold Exec.Loop_Eval_expr
    run_wp
    intro result answered
    cases result with
    | none =>
      have answered : (none : Option Bool).isSome = true := answered
      exact absurd answered (by decide)
    | some b =>
      run_wp
      intro t ok
      cases ok
      exact ⟨_, rfl, trivial⟩
  | not ok_e =>
    unfold Exec.Loop_Eval_expr
    run_wp
    intro result post
    obtain ⟨value, rfl, value_ok⟩ := (post : ExprPost _ _) _ ok_e
    cases value with
    | NV n => exact value_ok.elim
    | BV b =>
      run_wp
      intro t ok
      cases ok
      exact ⟨_, rfl, trivial⟩
  | lt ok_l ok_r =>
    unfold Exec.Loop_Eval_expr
    run_wp
    intro result post
    obtain ⟨value, rfl, value_ok⟩ := (post : ExprPost _ _) _ ok_l
    cases value with
    | BV b => exact value_ok.elim
    | NV n_l =>
      run_wp
      intro result post
      obtain ⟨value, rfl, value_ok⟩ := (post : ExprPost _ _) _ ok_r
      cases value with
      | BV b => exact value_ok.elim
      | NV n_r =>
        run_wp
        intro t ok
        cases ok
        exact ⟨_, rfl, trivial⟩

/-- The body of `Eval_stmt` keeps its contract. -/
theorem eval_stmt_keeps (s : Loop.stmt) :
    Holds HostOk Post (Exec.Loop_Eval_stmt call s) (StmtPost s) := by
  -- an untyped statement promises nothing
  by_cases typed : Loop.Stmt_ok s
  case neg => exact Holds.any (fun _ ok => absurd ok typed)
  cases typed with
  | nop =>
    unfold Exec.Loop_Eval_stmt
    run_wp
    exact fun _ => rfl
  | seq ok_l ok_r =>
    unfold Exec.Loop_Eval_stmt
    run_wp
    intro result post
    obtain rfl := (post : StmtPost _ _) ok_l
    run_wp
    intro result post
    obtain rfl := (post : StmtPost _ _) ok_r
    run_wp
    exact fun _ => rfl
  | cond ok_e ok_then ok_else =>
    unfold Exec.Loop_Eval_stmt
    run_wp
    intro result post
    obtain ⟨value, rfl, value_ok⟩ := (post : ExprPost _ _) _ ok_e
    cases value with
    | NV n => exact value_ok.elim
    | BV b =>
      cases b
      · run_wp
        intro result post
        obtain rfl := (post : StmtPost _ _) ok_else
        run_wp
        exact fun _ => rfl
      · run_wp
        intro result post
        obtain rfl := (post : StmtPost _ _) ok_then
        run_wp
        exact fun _ => rfl
  | loop ok_e ok_s =>
    unfold Exec.Loop_Eval_stmt
    run_wp
    intro result post
    obtain ⟨value, rfl, value_ok⟩ := (post : ExprPost _ _) _ ok_e
    cases value with
    | NV n => exact value_ok.elim
    | BV b =>
      cases b
      · run_wp
        exact fun _ => rfl
      · run_wp
        intro result post
        obtain rfl := (post : StmtPost _ _) ok_s
        run_wp
        -- the loop again: its contract is assumed, not proved here
        intro result post
        obtain rfl := (post : StmtPost _ _) (Loop.Stmt_ok.loop ok_e ok_s)
        run_wp
        exact fun _ => rfl
  | try_ ok_r =>
    unfold Exec.Loop_Eval_stmt
    run_wp
    -- nothing is known of the first alternative: it may end either way, or not end
    intro result _
    cases result with
    | some done =>
      run_wp
      exact fun _ => rfl
    | none =>
      run_wp
      intro result post
      obtain rfl := (post : StmtPost _ _) ok_r
      run_wp
      exact fun _ => rfl

/-- Every body keeps the contract of its request. -/
theorem body_keeps {A : Type} (req : Exec.Req A) : SatO HostOk Post (Post req) (body req) := by
  cases req with
  | Loop req =>
    cases req with
    | read n => exact Holds.host (fun _ answered => answered)
    | Eval_expr e => exact eval_expr_keeps e
    | Eval_stmt s => exact eval_stmt_keeps s

-- ============================================================
-- Soundness
-- ============================================================

/--
A typed statement never fails: its closed tree ends, if it ends, with
`some ()`, whatever the host answers to a read.
-/
theorem stmt_sound {s : Loop.stmt} (ok : Loop.Stmt_ok s) :
    Sat HostOk (fun result => result = some ())
      (tree (Exec.Req.Loop (Exec.Req_Loop.Eval_stmt s))) :=
  SatO.close body_keeps ((body_keeps _).weaken (fun _ post => (post : StmtPost _ _) ok))

/-- A typed expression never fails, and its value, if it has one, is of its type. -/
theorem expr_sound {e : Loop.expr} {t : Loop.ty} (ok : Loop.Expr_ok e t) :
    Sat HostOk (fun result => ∃ value, result = some value ∧ ValOk value t)
      (tree (Exec.Req.Loop (Exec.Req_Loop.Eval_expr e))) :=
  SatO.close body_keeps ((body_keeps _).weaken (fun _ post => (post : ExprPost _ _) _ ok))

/-- The statement that loops for ever. -/
def forever : Loop.stmt :=
  Loop.stmt.WHILE (Loop.expr.LIT (Loop.val.BV true)) Loop.stmt.SKIP

/-- The endless statement is typed, so the theorem covers it. -/
theorem forever_sound :
    Sat HostOk (fun result => result = some ())
      (tree (Exec.Req.Loop (Exec.Req_Loop.Eval_stmt forever))) :=
  stmt_sound (Loop.Stmt_ok.loop Loop.Expr_ok.lit_b Loop.Stmt_ok.nop)

end LoopProof
