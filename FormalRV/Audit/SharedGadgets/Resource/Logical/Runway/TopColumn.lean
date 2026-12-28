import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.PrepareColumns
import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# Runway resource column of `ge2021Ideal` at every parameter point: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.TopColumn` that read no
program: `toffPrepN`. Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.TopColumn` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## The Toffoli count of a runway preparation

The resource column of `ge2021Ideal` reads it twice, once for each data register. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (cosetPrepLowCost)
open CxGenvCongr

/-! ### The preparation defines, in any context -/

def toffPrepN (b cm G : Nat) : Nat :=
  (cm * (2 * (b + cm)) + (b + cm) * (2 * (b + cm)) + 2 * (b + cm)) +
    ∑ k ∈ Finset.range ((b + G - 1) / G - 1), 2 * rsInsW b cm G k

end GERunway
