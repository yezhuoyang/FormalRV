import FormalRV.QParamSpecPPM.Amplification.TResourceAmplification
import FormalRV.QParamSpecPPM.Amplification.ResetAmplification

/-!
# Scalar ceilings for quarter and T amplification factors

This module gives scalar ceilings for the quarter and T resource-map continuity summaries. The constants
bound the actual norm expressions using only in-range physical addresses: for example
`quarterFactor_le_eight`, `positiveFactor_le_seventy_two` and `negativeFactor_le_576`, built from
per-command bounds such as `mzInto_factor_le_four` and `qrJunkCom_factor_le_eight`. They do not assume
that a reset channel contracts the operator norm.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceAmplificationBounds

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamSpecPPM.ResourceAmplification
open FormalRV.QParamSpecPPM.TResourceAmplification
open scoped Matrix.Norms.L2Operator

/-- The bound interpreter assigns factor one to any well-typed unitary command. -/
theorem unitaryFactor_eq_one {dim : Nat} (u : BaseUCom dim) (hu : UCom.WellTyped dim u) :
    conjugationFactor (uc_eval u) = 1 := by
  unfold conjugationFactor
  rw [Matrix.l2_opNorm_conjTranspose, ← CStarRing.norm_star_mul_self]
  change ‖(uc_eval u)ᴴ * uc_eval u‖ = 1
  rw [uc_eval_unitary_of_wellTyped u hu, norm_one]

theorem projectorFactor_le_one (dim r : Nat) (b : Bool) :
    conjugationFactor (BaseUCom.proj r dim b) ≤ 1 := by
  unfold conjugationFactor
  rw [BaseUCom.proj_conjTranspose]
  have hn := OutcomeError.proj_norm_le r dim b
  nlinarith [norm_nonneg (BaseUCom.proj r dim b)]

/-- The resource-bit averaging factor is exactly one for an in-range bit. -/
theorem mixFactor_eq_one (dim r : Nat) (hr : r < dim) : mixFactor dim r = 1 := by
  unfold mixFactor
  rw [← uc_eval_X_eq, unitaryFactor_eq_one (BaseUCom.X r) (.app1 hr)]
  norm_num [norm_div]

theorem measuredX_factor_le_two (dim q r : Nat) (hr : r < dim) :
    factor (Com.meas q (Com.embedU (BaseUCom.X r)) (Com.cskip : BaseCom dim)) ≤ 2 := by
  simpa only [factor, unitaryFactor_eq_one (BaseUCom.X r) (.app1 hr), one_mul,
    one_add_one_eq_two] using!
    add_le_add (projectorFactor_le_one dim q true) (projectorFactor_le_one dim q false)

theorem mzInto_factor_le_four (dim A rr : Nat) (hA : A < dim) (hrr : rr < dim) :
    factor (mzIntoComC dim A rr) ≤ 4 := by
  have hfirst := measuredX_factor_le_two dim A rr hrr
  have hsecond := measuredX_factor_le_two dim rr A hA
  simpa only [mzIntoComC, factor, show (2 : ℝ) * 2 = 4 from by norm_num] using!
    mul_le_mul hsecond hfirst (factor_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)

theorem prepY_factor_eq_one (dim A : Nat) (hA : A < dim) :
    factor (prepYComC dim A) = 1 := by
  simp only [prepYComC, factor, unitaryFactor_eq_one (BaseUCom.H A) (.app1 hA),
    unitaryFactor_eq_one (BaseUCom.Rz (-(Real.pi / (2 : ℝ)^(0 : Nat))) A) (.app1 hA),
    unitaryFactor_eq_one (BaseUCom.Rz (-(Real.pi / (2 : ℝ)^(1 : Nat))) A) (.app1 hA), mul_one]

theorem measXrec_factor_le_two (dim A r1 : Nat) (hA : A < dim) (hr1 : r1 < dim) :
    factor (measXrecComC dim A r1) ≤ 2 := by
  simpa only [measXrecComC, factor, unitaryFactor_eq_one (BaseUCom.H A) (.app1 hA),
    one_mul, mul_one] using! measuredX_factor_le_two dim A r1 hr1

theorem qrJunkCom_factor_le_eight (dim A rr r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr1 : r1 < dim) :
    factor (qrJunkCom dim A rr r1) ≤ 8 := by
  have hm := mzInto_factor_le_four dim A rr hA hrr
  have hx := measXrec_factor_le_two dim A r1 hA hr1
  simpa only [qrJunkCom, factor, prepY_factor_eq_one dim A hA, mul_one,
    show (2 : ℝ) * 4 = 8 from by norm_num] using!
    mul_le_mul hx hm (factor_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)

/-- A quarter's resource map has a scalar continuity ceiling of eight. -/
theorem quarterFactor_le_eight (dim A rr r0 r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim) :
    quarterFactor dim A rr r0 r1 ≤ 8 := by
  simpa only [quarterFactor, mixFactor_eq_one dim r0 hr0, one_mul] using!
    qrJunkCom_factor_le_eight dim A rr r1 hA hrr hr1

theorem conditionalFactor_le (dim r : Nat) (B : ℝ) (hB : 0 ≤ B) :
    conditionalFactor dim r B ≤ B + 1 := by
  simpa only [conditionalFactor, mul_one] using!
    add_le_add (mul_le_mul_of_nonneg_left (projectorFactor_le_one dim r true) hB)
      (projectorFactor_le_one dim r false)

/-- The positive T resource map includes its conditional quarter branch. -/
theorem positiveFactor_le_seventy_two (dim A ar a0 a1 B br b0 b1 : Nat)
    (hA : A < dim) (har : ar < dim) (ha0 : a0 < dim) (ha1 : a1 < dim)
    (hB : B < dim) (hbr : br < dim) (hb0 : b0 < dim) (hb1 : b1 < dim) :
    positiveFactor dim A ar a0 a1 B br b0 b1 ≤ 72 := by
  have hqa := quarterFactor_le_eight dim A ar a0 a1 hA har ha0 ha1
  have hqb := quarterFactor_le_eight dim B br b0 b1 hB hbr hb0 hb1
  have hc : conditionalFactor dim a0 (quarterFactor dim B br b0 b1) ≤ 9 :=
    (conditionalFactor_le _ _ _ (quarterFactor_nonneg _ _ _ _ _)).trans (by linarith)
  simpa only [positiveFactor, show (9 : ℝ) * 8 = 72 from by norm_num] using!
    mul_le_mul hc hqa (quarterFactor_nonneg _ _ _ _ _) (by norm_num : (0 : ℝ) ≤ 9)

/-- Negative T includes one further fully applied quarter correction. -/
theorem negativeFactor_le_576 (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat)
    (hA : A < dim) (har : ar < dim) (ha0 : a0 < dim) (ha1 : a1 < dim)
    (hB : B < dim) (hbr : br < dim) (hb0 : b0 < dim) (hb1 : b1 < dim)
    (hC : C < dim) (hcr : cr < dim) (hc0 : c0 < dim) (hc1 : c1 < dim) :
    negativeFactor dim A ar a0 a1 B br b0 b1 C cr c0 c1 ≤ 576 := by
  have hp := positiveFactor_le_seventy_two dim A ar a0 a1 B br b0 b1
    hA har ha0 ha1 hB hbr hb0 hb1
  have hc := quarterFactor_le_eight dim C cr c0 c1 hC hcr hc0 hc1
  simpa only [negativeFactor, show (8 : ℝ) * 72 = 576 from by norm_num] using!
    mul_le_mul hc hp (positiveFactor_nonneg _ _ _ _ _ _ _ _ _) (by norm_num : (0 : ℝ) ≤ 8)

#verify_clean unitaryFactor_eq_one
#verify_clean projectorFactor_le_one
#verify_clean mixFactor_eq_one
#verify_clean qrJunkCom_factor_le_eight
#verify_clean quarterFactor_le_eight
#verify_clean conditionalFactor_le
#verify_clean positiveFactor_le_seventy_two
#verify_clean negativeFactor_le_576

end FormalRV.QParamSpecPPM.ResourceAmplificationBounds
