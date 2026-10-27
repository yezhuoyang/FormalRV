import FormalRV.QParamSpecPPM.Regions.ApproximateRegionBackward
import FormalRV.QParamSpecPPM.Amplification.ResourceAmplification
import FormalRV.QParamSpecPPM.Regions.HRegionCapsules

/-!
# Approximate interval interface for the emitted H cell

This module shows that the concrete emitted H cell supplies the reusable approximate interval interface
from scalar resource arithmetic alone (`single`, `single_backward`). Its compiler error is zero; its
actual reset and record junk still has an explicitly computed continuity bound (`leafFactor`,
`junkFactor`, `junk_lipschitz`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateHRegion

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamSpecPPM.ResourceAmplification FormalRV.QParamSpecPPM.ExactChannelBounds
open scoped Matrix.Norms.L2Operator

noncomputable def leafFactor (dim AB MB k : Nat) : ℝ :=
  quarterFactor dim (AB+k) (MB+3*k) (MB+3*k+1) (MB+3*k+2)

noncomputable def junkFactor (dim AB MB : Nat) : ℝ :=
  (leafFactor dim AB MB 2 * leafFactor dim AB MB 1) * leafFactor dim AB MB 0

theorem junkFactor_nonneg (dim AB MB : Nat) : 0 ≤ junkFactor dim AB MB :=
  mul_nonneg (mul_nonneg (quarterFactor_nonneg _ _ _ _ _) (quarterFactor_nonneg _ _ _ _ _))
    (quarterFactor_nonneg _ _ _ _ _)

theorem junk_lipschitz (dim AB MB : Nat) (σ τ : DensityMat dim) :
    ‖HRegion.junk dim AB MB σ - HRegion.junk dim AB MB τ‖ ≤
      junkFactor dim AB MB * ‖σ - τ‖ := by
  unfold HRegion.junk HRegion.leafJunk junkFactor leafFactor
  exact comp (mul_nonneg (quarterFactor_nonneg _ _ _ _ _) (quarterFactor_nonneg _ _ _ _ _))
    (quarter_lipschitz dim (AB+0) (MB+3*0) (MB+3*0+1) (MB+3*0+2))
    (comp (quarterFactor_nonneg _ _ _ _ _)
      (quarter_lipschitz dim (AB+1) (MB+3*1) (MB+3*1+1) (MB+3*1+2))
      (quarter_lipschitz dim (AB+2) (MB+3*2) (MB+3*2+1) (MB+3*2+2))) σ τ

/-- No channel, frame, cleanliness-preservation, or Lipschitz equation is a
caller premise. The actual existing H cell and its source gate are fixed here. -/
theorem single (dim D Q AB MB M : Nat) (hQ : Q < D) (hDA : D ≤ AB)
    (hAR : AB+3 ≤ MB) (hRM : MB+9 ≤ M) (hM : M < dim) :
    ApproximateRegionComposition.Capsule dim D M MB (MB+9)
      (HRegion.command dim Q AB MB M) (Com.embedU (BaseUCom.H Q))
      (HRegion.junk dim AB MB) 0 (factor (HRegion.command dim Q AB MB M))
      (junkFactor dim AB MB * factor (Com.embedU (BaseUCom.H Q) : BaseCom dim))
      (junkFactor dim AB MB) :=
  ApproximateRegionComposition.of_exact (HRegionCapsules.single dim D Q AB MB M
    hQ hDA hAR hRM hM) _ (junkFactor_nonneg dim AB MB) (junk_lipschitz dim AB MB)

/-- Reserving all prepared ancillas below `R` also supplies the stronger local
contract needed by the actual descending-loop allocator. -/
theorem single_backward (dim D R Q AB MB M : Nat) (hQ : Q < D) (hDA : D ≤ AB)
    (hAR : AB+3 ≤ R) (hR : R ≤ MB) (hRM : MB+9 ≤ M) (hM : M < dim) :
    ApproximateRegionBackward.Capsule dim D R M MB (MB+9)
      (HRegion.command dim Q AB MB M) (Com.embedU (BaseUCom.H Q))
      (HRegion.junk dim AB MB) 0 (factor (HRegion.command dim Q AB MB M))
      (junkFactor dim AB MB * factor (Com.embedU (BaseUCom.H Q) : BaseCom dim))
      (junkFactor dim AB MB) := by
  refine { toCapsule := single dim D Q AB MB M hQ hDA (hAR.trans hR) hRM hM
           record_floor := hR, floor_after_data := by omega
           preserves_past := ?_, command_preserves_past := ?_ }
  · intro a b ha hb ρ hρ
    apply HRegion.junk_preserves dim AB MB (by omega) (pool M a b)
      (pool_bounds dim M a b (by omega) hM) ?_ ρ hρ
    intro k hk w hw
    rw [mem_pool] at hw
    simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  · intro a b ha hb ρ hρ hV
    apply HRegion.command_preserves dim Q AB MB M (by omega) (hAR.trans hR) hRM hM
      (pool M a b) (pool_bounds dim M a b (by omega) hM) ?_ ?_ ρ
      (cleanOn_mono (HRegionCapsules.cell_subset M MB) hρ) hV
    · intro k hk w hw
      rw [mem_pool] at hw
      simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    · intro w hw
      rw [mem_pool] at hw
      omega

#verify_clean junk_lipschitz
#verify_clean single
#verify_clean single_backward

end FormalRV.QParamSpecPPM.ApproximateHRegion
