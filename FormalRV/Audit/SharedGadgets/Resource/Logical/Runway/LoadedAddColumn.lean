import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.CopyFoldedColumn
import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Runway resource column: the loaded lookup-addition with a folded window: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.LoadedAddColumn` that read no
program: `laRwCost`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.LoadedAddColumn` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: the loaded lookup-addition with a folded multiplicand window

The `gLaRwAtLoaded` copies the exponent window (`copyWindowTo`) and the multiplicand window
of the folded register (`geCopyFoldedWindow`), runs the unchanged `gLaRunwayAt`, and uncopies.
Its `clifford` line is `2·wExp + 2·min(wMul, vwWidth − k·wMul) + cliffLookupAdd(…)`. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN)
open GEWordContract

/-- one loaded lookup-addition: the lookup-add plus the four copies -/
def laRwCost (weV wmV Wv b g p k tOffv : Nat) (tT : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN (weV + wmV) b g p, toff := toffLookupAddN (weV + wmV) b g p,
    cliff := 2 * weV + 2 * cfTrips ((b + g - 1) / g) g p wmV k
      + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT,
    meas := measLookupAddN (weV + wmV) Wv }

end GERunway
