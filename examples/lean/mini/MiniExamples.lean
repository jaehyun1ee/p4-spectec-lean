/-
  Example theorems over the relations generated from
  `scripts/leanprep-mini.spectec`. Written by hand.

  Check with:  lake build && lake env lean MiniExamples.lean
-/
import Mini

open Test

/-- `BOOL` and `INT` as types of the example language. -/
abbrev tBool : type := type.BASETYPE baseType.BOOL
abbrev tInt : type := type.BASETYPE baseType.INT

/-- The otherwise clause of `$is_numeric`: no earlier clause applies to `BOOL`. -/
theorem is_numeric_bool : is_numeric baseType.BOOL false := by
  apply is_numeric.otherwise
  intro h
  cases h

/-- The first clause still gives `true` for `INT`. -/
theorem is_numeric_int : is_numeric baseType.INT true := is_numeric.c0

/-- `$is_numeric` is a function: `BOOL` is not numeric. -/
theorem is_numeric_bool_not_true : ¬ is_numeric baseType.BOOL true := by
  intro h
  cases h

/-- `BOOL` and `INT` are different types. -/
theorem bool_ne_int : ¬ Type_eq tBool tInt := by
  intro h
  cases h with
  | base h => cases h

/-- `Cast/not-equal` then `Cast_neq/tuple`: a tuple of `BOOL` widens to a tuple of `INT`. -/
theorem cast_tuple_ok : Cast (type.TUPLE [tBool]) (type.TUPLE [tInt]) castResult.OK := by
  apply Cast.not_equal
  · intro h
    cases h with
    | tuple _ h =>
      cases h with
      | cons h _ => exact bool_ne_int h
  · apply Cast_neq.ok
    apply Cast_neqOk.tuple (castResults := [castResult.OK])
    · rfl
    · apply LeanPrep.Cast_listOk.cons
      · exact CastOk.not_equal bool_ne_int Cast_neqOk.widen
      · exact LeanPrep.Cast_listOk.nil
    · intro r h
      simp at h
      exact h

/-- The otherwise rule of `Cast_neq`: no rule casts a tuple to `BOOL`. -/
theorem cast_tuple_fail : Cast (type.TUPLE [tInt]) tBool castResult.FAIL := by
  apply Cast.not_equal
  · intro h
    cases h
  · apply Cast_neq.fail
    intro ⟨r, h⟩
    cases h

/-- The otherwise rule does not fire where an earlier rule gives a result. -/
theorem cast_widen_not_fail : ¬ Cast tBool tInt castResult.FAIL := by
  intro h
  cases h with
  | not_equal _ h =>
    cases h with
    | ok h => cases h
    | fail h => exact h ⟨castResult.OK, Cast_neqOk.widen⟩

/-- A typing derivation through `Type_expr/cast`. -/
theorem type_cast :
    Type_expr (expr.CAST (type.TUPLE [tInt]) (expr.TUPLE [expr.TRUE])) (type.TUPLE [tInt]) := by
  apply Type_expr.cast (t_e := type.TUPLE [tBool])
  · apply Type_expr.tuple
    apply LeanPrep.Type_expr_list.cons
    · exact Type_expr.true
    · exact LeanPrep.Type_expr_list.nil
  · exact cast_tuple_ok
