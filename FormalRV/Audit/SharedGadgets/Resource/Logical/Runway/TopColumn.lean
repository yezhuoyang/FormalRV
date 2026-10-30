import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.PrepareColumns
import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.GenvCongr

/-!
# Runway resource column of `ge2021Ideal` at every parameter point: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.TopColumn` that read no program:
`toffPrepN`. Zhou2025 use them. `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.TopColumn` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: `ge2021Ideal` with runways, for every parameter

The parsed program lowers to its eight statements (`rwProg_elab`), and each statement's call
prices by its gadget's pricing lemma, so the circuit half holds at every parameter point. The spec
half evaluates the parsed `resource` line: the runway preparations, the `laChain` defines, the
existing ideal-read ladders and the two measurement bands. -/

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
