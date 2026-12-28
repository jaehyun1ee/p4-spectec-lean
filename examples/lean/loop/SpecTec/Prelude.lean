/-
  Helpers the generated files use. Written by hand; `p4spectec lean` copies it.
-/

set_option autoImplicit false

namespace SpecTec

/-- The truth value of a proposition, for a condition used as a `bool` value. -/
noncomputable def boolOf (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- The one-character text at a position of a text, if the position exists. -/
def textGet? (t : String) (i : Nat) : Option String :=
  Option.map (fun c => String.singleton c) (t.toList[i]?)

/-- The `n` characters of a text from position `i`. -/
def textSlice (t : String) (i n : Nat) : String :=
  String.ofList (List.take n (List.drop i t.toList))

/-- A text with the character at position `i` replaced by the text `c`. -/
def textSet (t : String) (i : Nat) (c : String) : String :=
  String.ofList (List.take i t.toList) ++ c ++ String.ofList (List.drop (i + 1) t.toList)

end SpecTec
