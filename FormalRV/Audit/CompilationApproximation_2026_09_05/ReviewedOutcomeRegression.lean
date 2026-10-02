import FormalRV.QParamSpecPPM.ProductionReviewedOutcomes

/-! The original source tolerances cannot be erased by a clause-only provenance check. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ReviewedOutcomeRegression

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpecPPM

def original : SpecBlock :=
  { (default : SpecBlock) with ensures := some { ket := default, err := some (.lit 1) } }

def stripped : SpecBlock :=
  { original with ensures := some { ket := default } }

theorem ordinary_clauses_do_not_pin_error : ApproximateSpec.SameClauses original stripped :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dropped_source_quantum_error_rejected : original.ensures ≠ stripped.ensures := by
  intro h
  have he := congrArg (Option.map Assertion.err) h
  cases he

theorem dropped_source_probability_error_rejected (source target : SpecBlock)
    (compiler continuity : SExpr) (checks : List CompilationChecks.Check) :
    ¬ SpecErrorReflection.Reviewed source target compiler continuity
      (some (.lit 1)) none none checks := by
  intro h
  have he := h.probability_transformation
  cases he

#verify_clean ordinary_clauses_do_not_pin_error
#verify_clean dropped_source_quantum_error_rejected
#verify_clean dropped_source_probability_error_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.ReviewedOutcomeRegression
