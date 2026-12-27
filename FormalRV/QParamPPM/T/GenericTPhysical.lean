import FormalRV.QParamPPM.T.GenericTChannel
import FormalRV.QParamPPM.Quarter.GenericQuarterPhysical

/-!
# T injection, reset, and the existing resource-junk witness

The actual T preparation is used after reset. Measurement and conditional-correction adapters
connect their emitted commands to the recorded/projector channel below. The T-specific quantum
calculation is complete here, at every register size and with arbitrary spectator entanglement.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericTChannel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TPreparation
open FormalRV.QParamPPM.TInjectionAlgebra FormalRV.QParamSpecPPM.Junk
open Matrix

/-- The recorded T channel after using the quarter capsule at the conditional correction. -/
noncomputable def tReduced {dim : Nat} (C : Square dim) (A rr r0 r1 : Nat)
    (ρ : DensityMat dim) : DensityMat dim :=
  corrected (rotOf (Real.pi / 4) C) r0 (corrected C r1
    (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
      (recorded r0 (fun b ↦ projHalf (pad_u dim A σz * C) b)
        (c_eval (prepTCom dim A) (c_eval (mzIntoComC dim A rr) ρ)))))

/-- Both T signs share the already-proved quarter-resource channel; the positive sign is
shown first. No clean-state assumption is made on the rotation ancilla before reset. -/
theorem tReduced_eq_junk {dim A rr r0 r1 : Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (hr : SuppAt dim rr false ρ)
    (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    tReduced C A rr r0 r1 ρ =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 8) C) ρ) := by
  have hclean := mzInto_lands_clean dim A rr hA hrr hAr ρ hr
  have hclean0 := suppAt_c_eval_of_fresh hr0 _
    (mzInto_fresh (Ne.symm hA0) (Ne.symm hr0')) h0
  have hclean1 := suppAt_c_eval_of_fresh hr1 _
    (mzInto_fresh (Ne.symm hA1) (Ne.symm hr1')) h1
  rw [tReduced, prepT_channel dim A _ hclean,
    recorded_t_channel_actual_order hA hr0 hr1 hr01 hA0 hA1 C hC hCA hC0 hC1 _ hclean0 hclean1]
  have hlocal : conjBy (rotOf (Real.pi / 8) C) (qrJunk dim A rr r0 r1 ρ) =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 8) C) ρ) :=
    qrJunk_resourceLocal _ (hCA.rotOf _) (hCr.rotOf _) (hC0.rotOf _) (hC1.rotOf _) ρ
  rw [← hlocal]
  refine congrArg (conjBy (rotOf (Real.pi / 8) C)) ?_
  simp only [qrJunk, Function.comp_apply, qrJunkCom, c_eval_useq]
  rw [prepY_channel dim A _ hclean, measXrec_channel dim A r1 hA (Ne.symm hA1)]
  simp only [recorded, projHalf_eq_halfProj, projX]

/-- The emitted final negative quarter changes the sign without changing the T-resource
witness. Its own additional quarter-resource witness composes outside this equality. -/
theorem negative_tReduced_eq_junk {dim A rr r0 r1 : Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (hr : SuppAt dim rr false ρ)
    (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    conjBy (rotOf (-(Real.pi / 4)) C) (tReduced C A rr r0 r1 ρ) =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 8)) C) ρ) := by
  rw [tReduced_eq_junk hA hrr hr0 hr1 hAr hA0 hA1 hr0' hr1' hr01 C hC
    hCA hCr hC0 hC1 ρ hr h0 h1]
  have hlocal : ∀ σ, conjBy (rotOf (-(Real.pi / 4)) C) (qrJunk dim A rr r0 r1 σ) =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) C) σ) :=
    qrJunk_resourceLocal _ (hCA.rotOf _) (hCr.rotOf _) (hC0.rotOf _) (hC1.rotOf _)
  rw [hlocal, ← conjBy_mul, negative_eighth_repair hC]

#verify_clean FormalRV.QParamPPM.GenericTChannel.tReduced_eq_junk
#verify_clean FormalRV.QParamPPM.GenericTChannel.negative_tReduced_eq_junk

end FormalRV.QParamPPM.GenericTChannel
