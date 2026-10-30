import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.CopyFoldedColumn
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.FoldColumns
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.LoadedAddColumn

/-!
# Runway resource column: one multiplication pass with folded runways: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplyAddColumn` that read no
program: `laSumCost`, `maRwCost`, `maCliffN`, `maRwCost_fields`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplyAddColumn` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: one multiplication pass with folded runways

The `gMultiplyAddRwLoaded` folds the source's runways, runs the unchanged window loop
(now over the loaded lookup-addition with a folded window) and unfolds. Its `toffoli` line adds
`toffFoldPair`, its `clifford` line `cliffFoldPair`. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_unrollAsc_sum)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN)
open GEWordContract

/-- the window loop's cost -/
def laSumCost (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  { t := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).t,
    toff := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).toff,
    cliff := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).cliff,
    rot := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).rot,
    meas := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).meas }

/-- one pass: fold, the window loop, unfold -/
def maRwCost (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  foldAllCost ((b + g - 1) / g) g p + (laSumCost we wm Wv b g p mv passv nwm tsz tT +
    unfoldAllCost ((b + g - 1) / g) g p)

/-! ### The per-window `clifford` sum and the fold-pair defines, evaluated -/

/-- its value, summed over the windows -/
def maCliffN (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range nwm, (2 * we + 2 * min wm (vwWidthN ((b + g - 1) / g) g p - k * wm)
    + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT)

/-! ### The `gMultiplyAddRwLoaded` column -/

/-- the pass's cost fields, in the source's shape -/
theorem maRwCost_fields (we wm Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    let P := (b + g - 1) / g
    let c := maRwCost we wm Wv b g p mv passv nwm tsz tT
    c.toff = nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1)) ∧
      c.t = 7 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.cliff = (P - 1) * (14 * (p - g) + 22) + maCliffN we wm Wv b g p mv passv nwm tsz tT ∧
      c.rot = 0 ∧ c.meas = nwm * measLookupAddN (we + wm) Wv := by
  intro P c
  simp only [c, maRwCost, laSumCost, foldAllCost, unfoldAllCost, laRwCost, cost_add_eq,
    Finset.sum_const, Finset.card_range, smul_eq_mul, maCliffN, Finset.sum_const_zero]
  refine ⟨by ring, by ring, ?_, by ring, by ring⟩
  have hs : ∑ k ∈ Finset.range nwm, (2 * we + 2 * cfTrips P g p wm k
      + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT) =
      ∑ k ∈ Finset.range nwm, (2 * we + 2 * min wm (vwWidthN P g p - k * wm)
        + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT) :=
    Finset.sum_congr rfl (fun k hk ↦ by
      rw [cfTrips_eq (le_trans (Nat.mul_le_mul_right wm (by
        have := Finset.mem_range.mp hk; omega)) hnw)])
  rw [hs]; ring

end GERunway
