import FormalRV.QParamSpecPPM.GuardedBackwardStructure

/-! Exact leaves with identity resource maps already preserve every private interval.
This lifts their existing local certificate without reproving measurement or frame semantics. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpecPPM.Junk

theorem of_exact_id {dim D R M lo hi : Nat} {guards : List Nat} {P S : BaseCom dim}
    {K L B : ℝ}
    (h : GuardedRegionComposition.Capsule dim D M lo hi guards P S id 0 K L B)
    (hD : D ≤ R) (hR : R ≤ lo) :
    Capsule dim D R M lo hi guards P S id 0 K L B := by
  refine {
    toCapsule := h, record_floor := hR, floor_after_data := hD
    preserves_past := fun _ _ _ _ _ hρ ↦ hρ
    command_preserves_past := ?_ }
  intro a b ha hb ρ hρ hpast
  have he := approxLowersUpToJunkOn_zero_iff.mp h.lowering ρ hρ
  rw [he]
  exact h.source_preserves a b (hD.trans ha)
    (hb.trans (h.ordered.trans h.record_before)) ρ hpast

#verify_clean of_exact_id

end FormalRV.QParamSpecPPM.GuardedRegionBackward
