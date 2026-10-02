import FormalRV.QParamSpecPPM.ScopedGuardedLoops
import FormalRV.QParamSpecPPM.ScopedProductionCore

/-! Conditional summaries computed from the child summaries and the source syntax.
The target amplification uses the child bound on projected clean inputs. Thus the producer
does not need a client-supplied target command or an independently assumed channel bound. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.ConditionalApproximation
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ConditionalFrameClosure
open scoped Matrix.Norms.L2Operator

theorem Capsule.cif_bounded {dim D M a b r : Nat} {G : List Nat}
    {P S : BaseCom dim} {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (h : Capsule dim D M a b G P S J e K L B) (hr : r < D) (hread : ReadOnly r S) :
    Capsule dim D M a b (r :: G) (Com.meas r P Com.cskip) (Com.meas r S Com.cskip)
      (conditionalJ r J) e (K + 1)
      ((B + 1) * ExactChannelBounds.factor (Com.meas r S Com.cskip)) (B + 1) := by
  refine { h.cif r hr hread with
    target_amp_nonneg := add_nonneg h.target_amp_nonneg zero_le_one
    target_bound := ?_ }
  intro ρ hρ
  have hp := h.pool_excludes (y := b) hr h.record_after
  have ht := h.target_bound _ (projected_clean hp true hρ)
  have hnorm := mul_le_mul_of_nonneg_left (projected_norm dim r true ρ)
    h.target_amp_nonneg
  have hf := projected_norm dim r false ρ
  simp only [c_eval, BaseUCom.proj_conjTranspose]
  apply (norm_add_le _ _).trans
  nlinarith [ht.trans hnorm]

#verify_clean Capsule.cif_bounded

end FormalRV.QParamSpecPPM.GuardedRegionComposition
