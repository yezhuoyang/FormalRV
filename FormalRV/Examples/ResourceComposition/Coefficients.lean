import FormalRV.Compile.NativePlan.NativePlanAllocation

/-!
# Repeated recursive resource summaries in allocation checks

This module is a regression for Lookup's repeated recursive resource summaries. The summary variable
`summary` is left arbitrary, so acceptance covers all parameter values and table interpretations:
`repeated_summary_checked` and `repeated_summary_bound` accept `lower ≤ upper` although
`residual_of_unequal_coefficients_nonzero` shows that the plain residual does not vanish, and
missing constants or coefficients, distinct terms and repeated consumption are refused while
reordered terms are accepted.
-/

namespace FormalRV.Examples.ResourceComposition.Coefficients
open FormalRV.Compile
open FormalRV.QEC.Parametric (IdxExpr)

def summary : IdxExpr := .var "summary"
def lower : IdxExpr := .add summary (.lit 24)
def upper : IdxExpr := .add (.mul summary (.lit 2)) (.lit 39)

theorem residual_of_unequal_coefficients_nonzero : NativePlanAllocation.residual lower upper ≠ .lit
    0 := by
  decide +kernel

theorem repeated_summary_checked : NativePlanAllocation.leCheck lower upper = true := by
  decide +kernel

theorem repeated_summary_bound (env : TranslationValidation.Environment) :
    env.eval lower ≤ env.eval upper :=
  NativePlanAllocation.le_sound repeated_summary_checked env

theorem missing_constant_refused :
    NativePlanAllocation.leCheck (.add summary (.lit 40)) upper = false := by
  decide +kernel

theorem missing_coefficient_refused :
    NativePlanAllocation.leCheck (.add (.mul summary (.lit 3)) (.lit 24)) upper = false := by
  decide +kernel

theorem distinct_terms_refused :
    NativePlanAllocation.leCheck (.var "other") upper = false := by
  decide +kernel

theorem reordered_terms_checked :
    IndexSumBounds.check (.add (.var "x") (.var "y"))
      (.add (.mul (.var "y") (.lit 2)) (.var "x")) = true := by
  decide +kernel

-- Consuming one coefficient twice must not manufacture a larger budget.
theorem repeated_consumption_refused :
    (IndexSumBounds.consumeAll [(summary, 1), (summary, 1)] [(summary, 1)]).isSome = false := by
  decide +kernel

#verify_clean residual_of_unequal_coefficients_nonzero
#verify_clean repeated_summary_checked
#verify_clean repeated_summary_bound
#verify_clean missing_constant_refused
#verify_clean missing_coefficient_refused
#verify_clean distinct_terms_refused
#verify_clean reordered_terms_checked
#verify_clean repeated_consumption_refused
end FormalRV.Examples.ResourceComposition.Coefficients
