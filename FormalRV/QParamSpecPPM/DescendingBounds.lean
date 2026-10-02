import FormalRV.QParamSpecPPM.ScopedProductionBounds

/-! Descending budgets use the execution-order recurrence, including unequal per-iteration
errors and amplification. Unit-amplification errors reduce to a sum; exact bodies stay exact. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProductionCore

open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

def Bounds.down (b : Nat → Bounds) (n : Nat) : Bounds :=
  ⟨errorFoldL (fun k ↦ (b k).error) (fun k ↦ (b k).idealAmp)
      (fun k ↦ (b k).targetAmp) (List.range n).reverse 0 1,
    ampFoldL (fun k ↦ (b k).targetAmp) (List.range n).reverse 1,
    ampFoldL (fun k ↦ (b k).idealAmp) (List.range n).reverse 1,
    ampFoldL (fun k ↦ (b k).junkAmp) (List.range n).reverse 1⟩

theorem Bounds.down_error_zero (b : Nat → Bounds) (n : Nat) (h : ∀ k, (b k).error = 0) :
    (Bounds.down b n).error = 0 := by
  simp only [Bounds.down, h, ScopedCheckedRunLoops.zero_error]

theorem Bounds.down_unit (ε : Nat → ℝ) (n : Nat) :
    Bounds.down (fun k ↦ ⟨ε k, 1, 1, 1⟩) n =
      ⟨((List.range n).map ε).sum, 1, 1, 1⟩ := by
  simp [Bounds.down, errorFoldL_one, RzLadderPacket.amp_one, List.map_reverse]

theorem Bounds.down_constant (ε : ℝ) (n : Nat) :
    Bounds.down (fun _ ↦ ⟨ε, 1, 1, 1⟩) n = ⟨(n : ℝ)*ε, 1, 1, 1⟩ := by
  simp [Bounds.down_unit]

#verify_clean Bounds.down
#verify_clean Bounds.down_error_zero
#verify_clean Bounds.down_unit
#verify_clean Bounds.down_constant

end FormalRV.QParamSpecPPM.ScopedProductionCore
