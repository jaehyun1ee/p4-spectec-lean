/-
Contracts written by hand for definitions of the P4 specification that
fail on some inputs. Written by hand.

A contract `post_X args result` says what `result` is when the input
`args` is as the definition expects, and nothing otherwise. `sweep.py`
puts the contracts of the definitions listed in `hand.txt` into `Post`.
-/
import SpecProof.P4.Body

namespace SpecProof.P4

/-- The kind of a base value at run time. The specification has no such notion; this one is ours. -/
inductive Kind : Type where
  | bool
  | int
  | bit (width : Nat)
  | sint (width : Nat)
  deriving DecidableEq

/-- The kind of a value, when it is a boolean or an integer. -/
def kindOf : IR.value → Option Kind
  | IR.value.BASEVALUE (IR.baseValue.BOOLVALUE (IR.boolValue.B _)) => some Kind.bool
  | IR.value.BASEVALUE (IR.baseValue.INTEGERVALUE (IR.integerValue.INTEGERLITERAL (P4.integerLiteral.D _))) =>
    some Kind.int
  | IR.value.BASEVALUE (IR.baseValue.INTEGERVALUE (IR.integerValue.INTEGERLITERAL (P4.integerLiteral.W w _))) =>
    some (Kind.bit w)
  | IR.value.BASEVALUE (IR.baseValue.INTEGERVALUE (IR.integerValue.INTEGERLITERAL (P4.integerLiteral.S w _))) =>
    some (Kind.sint w)
  | _ => none

/-- The result is a value of kind `kind`, not a failure. -/
@[contract]
def HasKind (kind : Kind) (result : Option IR.value) : Prop :=
  ∃ value, result = some value ∧ kindOf value = some kind

/-- A kind of numbers: an integer of any width, or of arbitrary precision. -/
@[contract]
def Kind.numeric : Kind → Prop
  | Kind.bool => False
  | _ => True

/-- A kind of fixed width. -/
@[contract]
def Kind.fixed : Kind → Prop
  | Kind.bit _ => True
  | Kind.sint _ => True
  | _ => False

/-- The kinds a unary operator takes. -/
@[contract]
def unopTakes : P4.unop → Kind → Prop
  | P4.unop.bang, kind => kind = Kind.bool
  | P4.unop.tilde, kind => kind.fixed
  | P4.unop.plus, kind => kind.numeric
  | P4.unop.x_, kind => kind.numeric

/-- Logical negation of a boolean is a boolean. -/
@[contract]
def post_ValOps_un_lnot (value : IR.value) (result : Option IR.value) : Prop :=
  kindOf value = some Kind.bool → HasKind Kind.bool result

/-- Unary plus of a number is a number of the same kind. -/
@[contract]
def post_ValOps_un_plus (value : IR.value) (result : Option IR.value) : Prop :=
  ∀ kind, kindOf value = some kind → kind.numeric → HasKind kind result

/-- Negation of a number is a number of the same kind. -/
@[contract]
def post_ValOps_un_minus (value : IR.value) (result : Option IR.value) : Prop :=
  ∀ kind, kindOf value = some kind → kind.numeric → HasKind kind result

/-- The complement of a fixed-width number is a number of the same kind. -/
@[contract]
def post_ValOps_un_bnot (value : IR.value) (result : Option IR.value) : Prop :=
  ∀ kind, kindOf value = some kind → kind.fixed → HasKind kind result

/-- A unary operator on a value of a kind it takes gives a value of that kind. -/
@[contract]
def post_ValOps_un_op (unop : P4.unop) (value : IR.value) (result : Option IR.value) : Prop :=
  ∀ kind, kindOf value = some kind → unopTakes unop kind → HasKind kind result

/--
A kind a saturating operation takes: a fixed width, at least one bit when signed.
The signed rules of `$bin_satplus` and `$bin_satminus` compute `w - 1` over
the naturals, so they do not apply at width zero.
-/
@[contract]
def Kind.saturates : Kind → Prop
  | Kind.bit _ => True
  | Kind.sint width => 1 ≤ width
  | _ => False

/-- Two values of one kind that the operation takes give a value of that kind. -/
@[contract]
def sameKind (takes : Kind → Prop) (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  ∀ kind, kindOf value_l = some kind → kindOf value_r = some kind → takes kind → HasKind kind result

/-- Two numbers of one kind compare: the comparison does not fail. -/
@[contract]
def compares (value_l value_r : IR.value) (result : Option Bool) : Prop :=
  ∀ kind, kindOf value_l = some kind → kindOf value_r = some kind → kind.numeric → result.isSome = true

@[contract]
def post_ValOps_bin_plus (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.numeric value_l value_r result

@[contract]
def post_ValOps_bin_minus (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.numeric value_l value_r result

@[contract]
def post_ValOps_bin_mul (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.numeric value_l value_r result

@[contract]
def post_ValOps_bin_satplus (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.saturates value_l value_r result

@[contract]
def post_ValOps_bin_satminus (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.saturates value_l value_r result

@[contract]
def post_ValOps_bin_band (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.fixed value_l value_r result

@[contract]
def post_ValOps_bin_bxor (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.fixed value_l value_r result

@[contract]
def post_ValOps_bin_bor (value_l value_r : IR.value) (result : Option IR.value) : Prop :=
  sameKind Kind.fixed value_l value_r result

@[contract]
def post_ValOps_bin_le (value_l value_r : IR.value) (result : Option Bool) : Prop :=
  compares value_l value_r result

@[contract]
def post_ValOps_bin_ge (value_l value_r : IR.value) (result : Option Bool) : Prop :=
  compares value_l value_r result

@[contract]
def post_ValOps_bin_lt (value_l value_r : IR.value) (result : Option Bool) : Prop :=
  compares value_l value_r result

@[contract]
def post_ValOps_bin_gt (value_l value_r : IR.value) (result : Option Bool) : Prop :=
  compares value_l value_r result

end SpecProof.P4
