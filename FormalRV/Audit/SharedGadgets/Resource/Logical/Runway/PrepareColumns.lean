import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Loops.MulFromLow
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.FoldColumns
import FormalRV.QParamSpec.Basis.Rail.BandsAndLoops
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Runway resource columns: inserting the runways and preparing a runway register: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.PrepareColumns` that read no
program: `rsInsW`, `prepRwCost`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.PrepareColumns` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: inserting the runways and preparing a runway register

`geInsertRunway` shifts the upper pieces, puts the fresh runway in superposition and subtracts it;
`geInsertRunways` repeats it for each runway (the shifted width shrinks with the runway's index);
`gePrepareRunways` is the existing coset preparation at width `bits + cm` followed by it. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq popcN)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (cosetPrepLowCost mulFromLowCliffN)

/-! ### `geInsertRunway` -/

/-- the shifted width of runway `p` -/
abbrev rsInsW (bits cm G p : Nat) : Nat := ((bits + G - 1) / G - p - 1) * G + cm

/-! ### `geInsertRunways` -/

/-- all `P − 1` runways -/
def insAllCost (bits cm G : Nat) : Cost :=
  { t := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 14 * rsInsW bits cm G k,
    toff := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 2 * rsInsW bits cm G k,
    cliff := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), (9 * rsInsW bits cm G k + 3 * cm) }

/-! ### `gePrepareRunways` -/

def prepRwCost (bits cm N Ninv k G : Nat) : Cost :=
  cosetPrepLowCost (bits + cm) cm N Ninv k + insAllCost bits cm G

end GERunway
