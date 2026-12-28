import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.PrepareColumns

/-!
# Runway resource column: copying a window of the folded register: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.CopyFoldedColumn` that
read no program: `cfTrips`, `cfTrips_eq`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.CopyFoldedColumn` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## Resource column: copying a window of the folded register

Three loops of `CX`, one per wire family (main bits, the top piece, the runway carries); their trip
counts add to the number of the window's positions below `vwWidth`. The source's
`min(wMul, vwWidth − k·wMul)` subtracts without truncation, so the column holds on the windows the
callers use, `k·wMul ≤ vwWidth`. -/

namespace FormalRV.Audit.SharedGadgets.Runway

open FormalRV.Audit.Shared.Runway
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_unrollAsc_const)
open FormalRV.Audit.Shared.WordContract

/-- the three loops' trip counts -/
def cfTrips (P G L W k : Nat) : Nat :=
  (min ((k + 1) * W) ((P - 1) * G) - k * W) +
    ((min ((k + 1) * W) ((P - 1) * G + L) - max (k * W) ((P - 1) * G)) +
      (min ((k + 1) * W) ((P - 1) * (G + 1) + L) - max (k * W) ((P - 1) * G + L)))

theorem cfTrips_eq {P G L W k : Nat} (hk : k * W ≤ vwWidthN P G L) :
    cfTrips P G L W k = min W (vwWidthN P G L - k * W) := by
  unfold cfTrips vwWidthN at *
  have h1 : (P - 1) * (G + 1) = (P - 1) * G + (P - 1) := by ring
  have h2 : (k + 1) * W = k * W + W := by ring
  rw [h1, h2] at *
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> omega

end FormalRV.Audit.SharedGadgets.Runway
