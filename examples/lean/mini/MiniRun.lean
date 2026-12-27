/-
Runs the generated interaction trees of the example on small inputs.
Written by hand.

Each `#guard` is one case of `MiniCheck.spectec`, which the SL interpreter
runs on the same input: `p4spectec run --rel Test#Check_<case>`.
The build fails when a tree does not give the result written here.
-/
import Mini

namespace MiniRun

abbrev INT : Test.type := .BASETYPE .INT
abbrev BOOL : Test.type := .BASETYPE .BOOL

/-- Runs one request with fuel for a hundred nested requests and no host. -/
def run {α : Type} (req : Exec.Req α) : Option (Option α) :=
  SpecTec.run Exec.handle SpecTec.noHost 100 req

-- `some (some v)` is the result `v`; `some none` is failure.
#guard run (.Test (.width (.TUPLE [INT, BOOL]))) == some (some 32)
#guard run (.Test (.width BOOL)) == some (some 1)
#guard run (.Test (.width (.TUPLE [BOOL, .TUPLE [INT]]))) == some (some 32)
#guard run (.Test (.is_numeric .BOOL)) == some (some false)
#guard run (.Test (.is_numeric .INT)) == some (some true)
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT]))) == some (some .OK)
#guard run (.Test (.Cast (.TUPLE [INT]) BOOL)) == some (some .FAIL)
#guard run (.Test (.Cast (.TUPLE [BOOL, .TUPLE [BOOL]]) (.TUPLE [INT, .TUPLE [INT]]))) == some (some .OK)
#guard run (.Test (.Cast INT INT)) == some (some .OK)
#guard run (.Test (.Cast INT BOOL)) == some (some .FAIL)
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT, INT]))) == some (some .FAIL)
#guard run (.Test (.Cast_neq INT BOOL)) == some (some .FAIL)
#guard run (.Test (.Type_eq (.TUPLE [INT, BOOL]) (.TUPLE [INT, BOOL]))) == some (some ())
#guard run (.Test (.Type_eq INT BOOL)) == some none
#guard run (.Test (.Type_eq (.TUPLE [INT]) (.TUPLE [INT, INT]))) == some none

-- The interpreter stops with an error here: `max_nat` of no number.
-- `SpecTec.Builtin.max_nat` is total and gives 0.
#guard run (.Test (.width (.TUPLE []))) == some (some 0)

-- Too little fuel is neither a result nor a failure.
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT]))) |>.isSome
#guard (SpecTec.run Exec.handle SpecTec.noHost 2 (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT])))).isNone

-- The top-level entry names the three ways a run ends.
#guard (SpecTec.enter Exec.handle SpecTec.noHost 100 (.Test (.Type_eq INT BOOL))) matches .stuck
#guard (SpecTec.enter Exec.handle SpecTec.noHost 100 (.Test (.width BOOL))) matches .done 1
#guard (SpecTec.enter Exec.handle SpecTec.noHost 1 (.Test (.width (.TUPLE [BOOL])))) matches .unknown

end MiniRun
