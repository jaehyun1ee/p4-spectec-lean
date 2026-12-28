/-
What the sweep proves about the P4 specification. Written by hand.

`Post` gives every request a contract: a definition the sweep kept does
not fail, and nothing is said of the others. `body_keeps` shows that the
generated body of every request keeps its contract, so the closed tree of
every request keeps it too. For a kept definition this reads: on every
input, and whatever the host answers, the tree does not end with a
failure. It may not end.
-/
import SpecProof.P4.Keeps

namespace SpecProof.P4

open SpecProof

/-- The closed tree of every request keeps the contract of the request. -/
theorem tree_keeps {A : Type} (req : Exec.Req A) : Sat HostOk (Post req) (tree body req) :=
  SatO.close body_keeps (body_keeps req)

/-- Entering a block of the evaluation context never fails. -/
theorem evalCtx_enter_total (EC : EvalCtx.evalContext) :
    Sat HostOk Total (tree body (Exec.Req.EvalCtx (Exec.Req_EvalCtx.enter EC))) :=
  tree_keeps (Exec.Req.EvalCtx (Exec.Req_EvalCtx.enter EC))

end SpecProof.P4
