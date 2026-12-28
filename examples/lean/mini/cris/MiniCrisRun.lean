/-
Walks the CRIS-shaped trees of the example on the inputs of `MiniRun.lean`.
Written by hand.

The tree is over the core events of CRIS alone, with the host that
answers nothing. A result is the leaf of the tree; failure is a tree
that stops at an event (`Take` in UB mode), which `walk` does not answer.
-/
import MiniCris

namespace MiniCrisRun

open itreeS MiniCris

abbrev INT : Test.type := .BASETYPE .INT
abbrev BOOL : Test.type := .BASETYPE .BOOL

/-- Where a walk ends. -/
inductive End (α : Type) : Type where
  /-- The tree ended with a result. -/
  | done (value : α)
  /-- The tree reached an event. -/
  | event
  /-- The steps ran out. -/
  | unknown

/-- Walks a tree for at most `steps` silent steps and stops at the first event. -/
def walk {E : CRIS.iEvent.{0}} {R : Type} : Nat → itree E R → End R
  | 0, _ => .unknown
  | steps + 1, tr =>
    match observe tr with
    | itreeF.RetF value => .done value
    | itreeF.TauF tr' => walk steps tr'
    | itreeF.VisF _ _ => .event

/-- Walks the closed tree of one request in UB mode. -/
def run {α : Type} (req : Exec.Req α) : End α :=
  walk 10000 (tree (E := CRIS.coreE.{0}) true noHost req)

#guard run (.Test (.width (.TUPLE [INT, BOOL]))) matches .done (32)
#guard run (.Test (.width BOOL)) matches .done (1)
#guard run (.Test (.width (.TUPLE [BOOL, .TUPLE [INT]]))) matches .done (32)
#guard run (.Test (.is_numeric .BOOL)) matches .done (false)
#guard run (.Test (.is_numeric .INT)) matches .done (true)
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT]))) matches .done (.OK)
#guard run (.Test (.Cast (.TUPLE [INT]) BOOL)) matches .done (.FAIL)
#guard run (.Test (.Cast (.TUPLE [BOOL, .TUPLE [BOOL]]) (.TUPLE [INT, .TUPLE [INT]]))) matches .done (.OK)
#guard run (.Test (.Cast INT INT)) matches .done (.OK)
#guard run (.Test (.Cast INT BOOL)) matches .done (.FAIL)
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT, INT]))) matches .done (.FAIL)
#guard run (.Test (.Cast_neq INT BOOL)) matches .done (.FAIL)
#guard run (.Test (.Type_eq (.TUPLE [INT, BOOL]) (.TUPLE [INT, BOOL]))) matches .done (())
#guard run (.Test (.Type_eq INT BOOL)) matches .event
#guard run (.Test (.Type_eq (.TUPLE [INT]) (.TUPLE [INT, INT]))) matches .event
#guard run (.Test (.width (.TUPLE []))) matches .done (0)

-- Failure is the same event in NB mode.
#guard walk 10000 (tree (E := CRIS.coreE.{0}) false noHost (.Test (.Type_eq INT BOOL))) matches .event

-- Too few steps is neither a result nor a failure.
#guard walk 3 (tree (E := CRIS.coreE.{0}) true noHost (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT])))) matches .unknown

end MiniCrisRun
