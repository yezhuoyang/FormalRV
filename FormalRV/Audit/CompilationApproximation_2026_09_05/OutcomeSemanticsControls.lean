import FormalRV.QParamSpecPPM.ApproximateOutcomes
import FormalRV.Verifier.ProofGate

/-! Semantic controls: probability tolerances are real absolute errors. Exact deterministic
claims do not survive arbitrary output changes, and a lower bound is weakened by its budget. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.OutcomeSemanticsControls

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateOutcomes

theorem changed_probability_fails_exact : ¬ comparisonWithin .eq (1 / 2) 1 0 := by
  rw [comparisonWithin_eq]
  norm_num

theorem declared_error_permits_change : comparisonWithin .eq (1 / 2) 1 (1 / 2) := by
  rw [comparisonWithin_eq]
  norm_num

theorem smaller_error_refuses_change : ¬ comparisonWithin .eq (1 / 2) 1 (1 / 4) := by
  rw [comparisonWithin_eq]
  norm_num

theorem deterministic_lower_bound_still_has_teeth (δ : ℝ) (hδ : δ < 1) :
    ¬ comparisonWithin .ge 0 1 δ := by
  intro h
  have hlow := comparisonWithin_ge h
  linarith

theorem source_bound_loses_only_written_error (actual p δ : ℝ)
    (h : comparisonWithin .ge actual p δ) : p - δ ≤ actual := comparisonWithin_ge h

#verify_clean changed_probability_fails_exact
#verify_clean declared_error_permits_change
#verify_clean smaller_error_refuses_change
#verify_clean deterministic_lower_bound_still_has_teeth

end FormalRV.Audit.CompilationApproximation_2026_09_05.OutcomeSemanticsControls
