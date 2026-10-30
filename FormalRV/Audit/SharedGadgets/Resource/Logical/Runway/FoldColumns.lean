import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Runway resource columns: folding and unfolding all runways: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.FoldColumns` that read no program:
`foldAllCost`, `unfoldAllCost`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.FoldColumns` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: folding and unfolding all runways

`geFoldRunways` repeats `geFoldOne` over the `P − 1` runways, `geUnfoldRunways` repeats
`geUnfoldOne` in descending order; every trip costs the same, one runway's fold. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq popcN)

/-! ### `geFoldRunways` and `geUnfoldRunways` -/

/-- `P − 1` folds of `L − G` runway wires each -/
def foldAllCost (P G L : Nat) : Cost :=
  { t := (P - 1) * (14 * (L - G + 1)), toff := (P - 1) * (2 * (L - G + 1)),
    cliff := (P - 1) * (6 + 2 * (L - G) + 4 * (L - G + 1)) }

def unfoldAllCost (P G L : Nat) : Cost :=
  { t := (P - 1) * (14 * (L - G + 1)), toff := (P - 1) * (2 * (L - G + 1)),
    cliff := (P - 1) * (8 + 4 * (L - G) + 4 * (L - G + 1)) }

end GERunway
