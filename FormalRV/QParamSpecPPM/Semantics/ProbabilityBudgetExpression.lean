import FormalRV.QParamSpecPPM.Semantics.ApproximateOutcomes

/-! The emitted conservative probability expression uses the existing real-valued evaluator.
Its `dim` parameter must be present and agree with the semantic ambient dimension. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProbabilityBudgetExpression

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes

def dimensionFactor : SExpr := .pow (.lit 2) (.mul (.lit 2) (.var "dim"))

def conservative (e : SExpr) : SExpr := .mul dimensionFactor e

theorem dimensionFactor_value (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    SExpr.evalF de fuel c dimensionFactor = (((2 : ℝ) ^ (2 * dim)) : ℂ) := by
  simp only [dimensionFactor, SExpr.evalF, hd]
  have h : ((2 : Nat) : ℂ) * (dim : ℂ) = ((2 * dim : Nat) : ℂ) :=
    (Nat.cast_mul 2 dim).symm
  rw [h, toI_natCast, zpow_natCast]
  simp

theorem conservative_value (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (e : SExpr) :
    budgetValue de fuel c (some (conservative e)) =
      (2 : ℝ) ^ (2 * dim) * (SExpr.evalF de fuel c e).re := by
  rw [budgetValue_some]
  rw [conservative, SExpr.evalF, dimensionFactor_value de fuel c dim hd]
  simp only [← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- An explicit, real, nonnegative source expression remains valid after multiplication. -/
theorem conservative_wellFormed (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hbound : "dim" ∈ c.vars.map Prod.fst)
    (e : SExpr) (hw : budgetWellFormed de fuel c (some e)) :
    budgetWellFormed de fuel c (some (conservative e)) := by
  change errorWellFormed de fuel c { ket := default, err := some e } at hw
  change errorWellFormed de fuel c { ket := default, err := some (conservative e) }
  rcases hw with ⟨ha, ⟨hi, hr⟩, hn⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simpa [errorArraysBound, conservative, dimensionFactor, errorArrayNames] using ha
  · have hdim : (c.vars.map Prod.fst).contains "dim" = true := List.contains_iff_mem.mpr hbound
    simpa only [errorInputsSupplied, ErrorInputs.Supplied, ErrorInputs.check, conservative,
      dimensionFactor, List.contains_nil, Bool.false_or, Bool.true_and, hdim] using hi
  · change (SExpr.evalF de fuel c (conservative e)).im = 0
    change (SExpr.evalF de fuel c e).im = 0 at hr
    rw [conservative, SExpr.evalF, dimensionFactor_value de fuel c dim hd]
    simp only [← Complex.ofReal_pow,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hr, mul_zero, zero_mul, add_zero]
  · change 0 ≤ budgetValue de fuel c (some (conservative e))
    rw [conservative_value de fuel c dim hd]
    exact mul_nonneg (pow_nonneg (by norm_num) _) hn

#verify_clean FormalRV.QParamSpecPPM.ProbabilityBudgetExpression.conservative_value
#verify_clean FormalRV.QParamSpecPPM.ProbabilityBudgetExpression.conservative_wellFormed

end FormalRV.QParamSpecPPM.ProbabilityBudgetExpression
