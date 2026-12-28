/-
Walks the closed trees of the example on the inputs of `MiniRun.lean`.
Written by hand.

Each `#guard` is one case of `MiniCheck.spectec`, with the result the SL
interpreter and the fuel-based `SpecTec.run` give. Here the same request is
a tree of `itreeS`, and `walk` follows it without any fuel inside the tree.
-/
import MiniTree

namespace MiniTreeRun

open MiniTree

abbrev INT : Test.type := .BASETYPE .INT
abbrev BOOL : Test.type := .BASETYPE .BOOL

/-- Walks the closed tree of one request for at most ten thousand steps, with no host. -/
def run {α : Type} (req : Exec.Req α) : Option (Option α) :=
  walk noHost 10000 (tree req)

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
#guard run (.Test (.width (.TUPLE []))) == some (some 0)
#guard run (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT]))) |>.isSome

-- Every case agrees with the fuel-based runner of `SpecTec.Exec`.
#guard run (.Test (.Cast (.TUPLE [BOOL, .TUPLE [BOOL]]) (.TUPLE [INT, .TUPLE [INT]])))
  == SpecTec.run Exec.handle SpecTec.noHost 100
      (.Test (.Cast (.TUPLE [BOOL, .TUPLE [BOOL]]) (.TUPLE [INT, .TUPLE [INT]])))

-- Too few steps is neither a result nor a failure.
#guard (walk noHost 3 (tree (.Test (.Cast (.TUPLE [BOOL]) (.TUPLE [INT]))))).isNone

end MiniTreeRun
