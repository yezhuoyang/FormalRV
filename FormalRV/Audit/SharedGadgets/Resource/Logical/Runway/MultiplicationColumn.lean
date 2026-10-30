import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.MultiplyAddColumn

/-!
# Runway resource column: a two-pass multiplication: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplicationColumn` that read no
program: `mulRwCost`, `pairCliffN`, `mulRwCost_fields`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplicationColumn` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: a multiplication (two passes) and the modular exponentiation

`gMultiplicationRwLoaded` is two runway passes; `gModExpIdealLoaded` repeats it over the
multiplications. Their `resource` lines are the passes' lines doubled and the `laChain` defines,
which now carry the fold pairs. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN
  measLaChainN)
open GEWordContract

/-! ### `gMultiplicationRwLoaded` -/

/-- the two passes of a multiplication -/
def mulRwCost (we wm Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  maRwCost we wm Wv b g p mv 0 nwm tsz tT + maRwCost we wm Wv b g p mv 1 nwm tsz tT

/-! ### The two-pass `clifford` sum -/

def pairCliffN (we wm Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ q ∈ Finset.range 2, (((b + g - 1) / g - 1) * (14 * (p - g) + 22) +
    maCliffN we wm Wv b g p mv q nwm tsz tT)

/-! ### The `gMultiplicationRwLoaded` column -/

theorem mulRwCost_fields (we wm Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    let P := (b + g - 1) / g
    let c := mulRwCost we wm Wv b g p mv nwm tsz tT
    c.toff = 2 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.t = 14 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.cliff = pairCliffN we wm Wv b g p mv nwm tsz tT ∧
      c.rot = 0 ∧ c.meas = 2 * nwm * measLookupAddN (we + wm) Wv := by
  intro P c
  obtain ⟨a1, a2, a3, a4, a5⟩ := maRwCost_fields we wm Wv b g p mv 0 nwm tsz tT tB hnw
  obtain ⟨b1, b2, b3, b4, b5⟩ := maRwCost_fields we wm Wv b g p mv 1 nwm tsz tT tB hnw
  simp only [c, mulRwCost, cost_add_eq, pairCliffN, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  refine ⟨by ring, by ring, by ring, rfl, by ring⟩

end GERunway
