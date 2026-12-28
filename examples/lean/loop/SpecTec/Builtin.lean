/-
  Builtin functions whose meaning does not depend on the specification.
  Written by hand; `p4spectec lean` copies it and the generated host files
  define the specification's builtins of the same names by these.

  The interpreter rejects some inputs (`max_nat []`, a negative `int_to_nat`).
  A Lean function is total, so each such input has a value here; it is named
  in the comment of the function.
-/

set_option autoImplicit false

namespace SpecTec.Builtin

/-- `nat` as `int`. -/
def nat_to_int (n : Nat) : Int := Int.ofNat n

/-- `int` as `nat`. A negative integer gives `0`; the interpreter rejects it. -/
def int_to_nat (i : Int) : Nat := Int.toNat i

/-- The sum of a list of naturals. -/
def sum_nat (ns : List Nat) : Nat := ns.foldl (· + ·) 0

/-- The sum of a list of integers. -/
def sum_int (is : List Int) : Int := is.foldl (· + ·) 0

/-- The largest natural. The empty list gives `0`; the interpreter rejects it. -/
def max_nat : List Nat → Nat
  | [] => 0
  | n :: ns => ns.foldl max n

/-- The smallest natural. The empty list gives `0`; the interpreter rejects it. -/
def min_nat : List Nat → Nat
  | [] => 0
  | n :: ns => ns.foldl min n

/-- The largest integer, `0` for the empty list as in the interpreter. -/
def max_int : List Int → Int
  | [] => 0
  | i :: is => is.foldl max i

/-- The smallest integer, `0` for the empty list as in the interpreter. -/
def min_int : List Int → Int
  | [] => 0
  | i :: is => is.foldl min i

/-- A list reversed. -/
def rev_ (X : Type) (xs : List X) : List X := xs.reverse

/-- Lists joined in order. -/
def concat_ (X : Type) (xss : List (List X)) : List X := xss.flatten

/-- The first `n` elements of a list and the rest. -/
def partition_ (X : Type) (xs : List X) (n : Nat) : List X × List X := (xs.take n, xs.drop n)

/-- Two to the power of a natural. -/
def pow2 (n : Nat) : Int := Int.ofNat (2 ^ n)

end SpecTec.Builtin
