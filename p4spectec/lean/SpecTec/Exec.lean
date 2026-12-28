/-
Support for the generated interaction trees. Written by hand.

A generated body runs in `OptionT m`: `failure` is a rule or a clause that
does not apply, and `a <|> b` tries `b` when `a` fails. The body never
calls another body: it asks for one with `call (request)`, and the
generated `handle` answers a request with the body it names. A body is
generic in the monad `m`, so the same text is an interaction tree when `m`
is a tree monad, and a plain function when `m` is `Option` (`run` below).
-/
set_option autoImplicit false

namespace SpecTec

/-- Fails unless the condition holds. -/
def check {m : Type → Type _} [Monad m] (cond : Bool) : OptionT m Unit :=
  if cond then pure () else failure

/-- The value of an option, or failure. -/
def ofOption {m : Type → Type _} [Monad m] {α : Type} : Option α → OptionT m α
  | some value => pure value
  | none => failure

/-- Runs a computation and reports whether it produced a result, without failing. -/
def attempt {m : Type → Type _} [Monad m] {α : Type} (body : OptionT m α) : OptionT m (Option α) :=
  OptionT.lift body.run

/-- Both values, when both options have one. -/
def zipOption {α β : Type} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _ => none

/-- The handler type of a specification: it answers a request given how to ask further ones. -/
abbrev Handler.{u} (Req : Type → Type 1) : Type (max 1 (u + 1)) :=
  {m : Type → Type u} → [Monad m] →
    ({α : Type} → Req α → OptionT m α) → ({α : Type} → Req α → OptionT m α) →
    {α : Type} → Req α → OptionT m α

/-- A host that answers no request. -/
def noHost {Req : Type → Type 1} {α : Type} (_ : Req α) : Option (Option α) :=
  some none

/--
Runs a request with the generated handler, for checking small inputs.

Each nested request spends one unit of fuel. The outer `none` is fuel
running out; `some none` is failure; `some (some a)` is the result.
-/
def run {Req : Type → Type 1} (handle : Handler Req)
    (host : {α : Type} → Req α → Option (Option α)) : Nat → {α : Type} → Req α → Option (Option α)
  | 0, _, _ => none
  | fuel + 1, _, req =>
    (handle (m := Option) (fun req' => OptionT.mk (host req'))
      (fun req' => OptionT.mk (run handle host fuel req')) req).run

/-- How a run from the top ends. Only here is being stuck told apart from a result. -/
inductive Outcome (α : Type) : Type where
  /-- The specification produced a result. -/
  | done (value : α)
  /-- No rule applied: the specification says nothing about this input. -/
  | stuck
  /-- The fuel ran out before an answer. -/
  | unknown

/--
The top-level entry: runs one request and names how it ended.

This is a skeleton. A failure inside the run is an ordinary "this rule
does not apply"; it becomes `stuck` only when it reaches this entry.
-/
def enter {Req : Type → Type 1} (handle : Handler Req)
    (host : {α : Type} → Req α → Option (Option α)) (fuel : Nat) {α : Type} (req : Req α) : Outcome α :=
  match run handle host fuel req with
  | none => .unknown
  | some none => .stuck
  | some (some value) => .done value

end SpecTec
