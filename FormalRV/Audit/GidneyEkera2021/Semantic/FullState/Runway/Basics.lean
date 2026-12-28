import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRow
import FormalRV.QParamSpec.GenvCongr

/-!
# The coset amplitude of the runway rows

This module defines `ampE`, the coset amplitude `α(z) * (1/sqrt(2^E))` of the runway rows for an
exponent expression `E`, in any define table, and proves its value `ampE_value`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail

/-- the amplitude `α(z) * (1/sqrt(2^E))` for an exponent expression `E` -/
def ampE (E : SExpr) : SExpr :=
  (SExpr.amp "α" (.var "z")).mul ((SExpr.lit 1).div ((SExpr.lit 2).pow E).sqrt)

theorem ampE_value (de : DefEnv) (Fu : Nat) (cc : Ctx) (E : SExpr) (m zv : Nat)
    (hm : SExpr.evalF de Fu cc E = ((m : Nat) : ℂ)) (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ)) :
    SExpr.evalF de Fu cc (ampE E) = cc.lookupAmp "α" zv * (Real.sqrt 2 / 2 : ℂ) ^ m := by
  have hpow : SExpr.evalF de Fu cc ((SExpr.lit 2).pow E) = ((2 ^ m : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) hm
  have hre : (((2 ^ m : Nat) : ℂ)).re = (2 : ℝ) ^ m := by
    rw [Complex.natCast_re]; push_cast; ring
  have hsq : SExpr.evalF de Fu cc ((SExpr.lit 2).pow E).sqrt
      = ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hpow, hre]
  have hA : SExpr.evalF de Fu cc ((SExpr.lit 1).div ((SExpr.lit 2).pow E).sqrt)
      = (Real.sqrt 2 / 2 : ℂ) ^ m := by
    rw [show SExpr.evalF de Fu cc ((SExpr.lit 1).div ((SExpr.lit 2).pow E).sqrt)
          = SExpr.evalF de Fu cc (SExpr.lit 1)
            / SExpr.evalF de Fu cc ((SExpr.lit 2).pow E).sqrt from by
        conv_lhs => rw [SExpr.evalF]]
    rw [evalF_lit_any, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
    norm_num
  have hamp : SExpr.evalF de Fu cc (SExpr.amp "α" (.var "z"))
      = cc.lookupAmp "α" (toN (SExpr.evalF de Fu cc (.var "z"))) := by
    simp only [SExpr.evalF]
  rw [ampE, evalF_mul_any, hamp, valN_toN (valN_var _ _ _ _ _ hz), hA]

end FormalRV.Audit.GidneyEkera2021.Runway
