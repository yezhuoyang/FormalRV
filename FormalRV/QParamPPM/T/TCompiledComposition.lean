import FormalRV.QParamPPM.T.GenericTPhysical
import FormalRV.QParamSpecPPM.Capsules.ConditionalCapsule

/-!
# Composing the physical quarter capsule inside T injection

The T prefix consists of the separately proved reset, preparation, recorded measurements and
Pauli frame. The child quarter capsule supplies its own resource channel. This theorem derives
the complete T resource channel, including the untaken conditional branch.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TCompiledComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericTChannel
open FormalRV.QParamPPM.TPreparation FormalRV.QParamPPM.TInjectionAlgebra
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open Matrix

theorem clean_project_other {dim r : Nat} {W : List Nat} (hr : r ∉ W)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true) := by
  intro w hw
  have hrw : r ≠ w := fun he ↦ hr (he.symm ▸ hw)
  exact suppAt_proj_other hrw true (hρ w hw)

/-- The complete positive T injection, using the independently proved prefix and quarter
capsules. No error bound or semantic equality for the enclosing T injection is assumed. -/
theorem positive {dim A rr r0 r1 : Nat} {Wb : List Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (preCmd quarter : BaseCom dim) (Jb : DensityMat dim → DensityMat dim)
    (hquarter : ∀ σ, CleanOn dim Wb σ →
      c_eval quarter σ = Jb (conjBy (rotOf (Real.pi / 4) C) σ))
    (hrb : r0 ∉ Wb) (ρ : DensityMat dim)
    (hr : SuppAt dim rr false ρ) (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ)
    (hprefix : c_eval preCmd ρ =
      corrected C r1 (recorded r1 (fun b ↦ projHalf (pad_u dim A σx) b)
        (recorded r0 (fun b ↦ projHalf (pad_u dim A σz * C) b)
          (c_eval (prepTCom dim A) (c_eval (mzIntoComC dim A rr) ρ)))))
    (hclean : CleanOn dim Wb (c_eval preCmd ρ)) :
    c_eval (Com.useq preCmd (Com.meas r0 quarter Com.cskip)) ρ =
      conditionalJ r0 Jb (qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 8) C) ρ)) := by
  have hc := matrix_on hquarter (clean_project_other hrb)
    ((hC0.rotOf (Real.pi / 4)).proj true) (c_eval preCmd ρ) hclean
  change c_eval (Com.meas r0 quarter Com.cskip) (c_eval preCmd ρ) =
    conditionalJ r0 Jb (corrected (rotOf (Real.pi / 4) C) r0 (c_eval preCmd ρ)) at hc
  rw [c_eval_useq, hc, hprefix]
  change conditionalJ r0 Jb (tReduced C A rr r0 r1 ρ) = _
  rw [tReduced_eq_junk hA hrr hr0 hr1 hAr hA0 hA1 hr0' hr1' hr01 C hC
    hCA hCr hC0 hC1 ρ hr h0 h1]

/-- The final negative quarter composes its own resource channel after the positive T
channel. Resource locality is the previously proved capsule property, independent of input. -/
theorem negative {dim : Nat} {Wc : List Nat}
    (C : Square dim) (hC : C * C = 1) (positiveT negativeQuarter : BaseCom dim)
    (Jt Jc : DensityMat dim → DensityMat dim)
    (hquarter : ∀ σ, CleanOn dim Wc σ →
      c_eval negativeQuarter σ = Jc (conjBy (rotOf (-(Real.pi / 4)) C) σ))
    (hlocal : ResourceLocal (rotOf (-(Real.pi / 4)) C) Jt)
    (ρ : DensityMat dim)
    (hpositive : c_eval positiveT ρ = Jt (conjBy (rotOf (Real.pi / 8) C) ρ))
    (hclean : CleanOn dim Wc (c_eval positiveT ρ)) :
    c_eval (Com.useq positiveT negativeQuarter) ρ =
      Jc (Jt (conjBy (rotOf (-(Real.pi / 8)) C) ρ)) := by
  have hl : ∀ σ, conjBy (rotOf (-(Real.pi / 4)) C) (Jt σ) =
      Jt (conjBy (rotOf (-(Real.pi / 4)) C) σ) := hlocal
  rw [c_eval_useq, hquarter _ hclean, hpositive, hl, ← conjBy_mul,
    negative_eighth_repair hC]

#verify_clean FormalRV.QParamPPM.TCompiledComposition.positive
#verify_clean FormalRV.QParamPPM.TCompiledComposition.negative

end FormalRV.QParamPPM.TCompiledComposition
