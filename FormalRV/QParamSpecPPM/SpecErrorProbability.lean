import FormalRV.QParamSpecPPM.SpecErrorEmission
import FormalRV.QParamSpecPPM.ApproximateOutcomes

/-! The emitted probability recurrence reuses the source's already approximate outcome column. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorEmission

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ApproximateOutcomes

theorem probability_value (de : DefEnv) (fuel : Nat) (c : Ctx)
    (compiler source : Option SExpr) :
    budgetValue de fuel c (combine compiler (.lit 1) source) =
      budgetValue de fuel c compiler + budgetValue de fuel c source := by
  cases compiler <;> cases source <;>
    simp [combine, budgetValue_none, budgetValue_some, evalF_add_any, evalF_mul_any,
      evalF_lit_any]

/-- This is the triangle inequality for the existing comparison predicate, retaining its
original ideal probability and comparison operator. -/
theorem comparison_of_approximate_source (op : CmpOp) (actual source bound ε δ : ℝ)
    (hs : comparisonWithin op source bound δ) (hc : |actual - source| ≤ ε) :
    comparisonWithin op actual bound (ε + δ) := by
  obtain ⟨ideal, hi, he⟩ := hs
  exact ⟨ideal, hi, (abs_sub_le actual source ideal).trans (add_le_add hc he)⟩

/-- Local compilation contributes only its own readout discrepancy. An authored source
tolerance is added once, including when the original outcomes form a conjunction. -/
theorem outcomes_of_approximate_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (ε δ : ℝ) (o : Outcomes)
    (hs : outcomesWithin de fuel c dim σ δ o)
    (hc : readoutsClose de fuel c dim ρ σ ε o) :
    outcomesWithin de fuel c dim ρ (ε + δ) o := by
  induction o with
  | none => trivial
  | prCmp => exact comparison_of_approximate_source _ _ _ _ _ _ hs hc
  | prPred => exact comparison_of_approximate_source _ _ _ _ _ _ hs hc
  | and l r hl hr => exact ⟨hl hs.1 hc.1, hr hs.2 hc.2⟩

theorem emitted_outcomes (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (compiler source : Option SExpr) (o : Outcomes)
    (hs : outcomesWithin de fuel c dim σ (budgetValue de fuel c source) o)
    (hc : readoutsClose de fuel c dim ρ σ (budgetValue de fuel c compiler) o) :
    outcomesWithin de fuel c dim ρ
      (budgetValue de fuel c (combine compiler (.lit 1) source)) o := by
  rw [probability_value]
  exact outcomes_of_approximate_source de fuel c dim ρ σ _ _ o hs hc

#verify_clean probability_value
#verify_clean comparison_of_approximate_source
#verify_clean outcomes_of_approximate_source
#verify_clean emitted_outcomes

end FormalRV.QParamSpecPPM.SpecErrorEmission
