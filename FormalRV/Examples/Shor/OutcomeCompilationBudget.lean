import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpecPPM.ProbabilityBudgetExpression
import FormalRV.QParamSpecPPM.OutcomeBudget

/-!
# The probability budget actually printed in the canonical Shor artifact

This file pins the target row's expression, input writer, and readout width. It discharges the
normalization and dimensional factors in the generic probability-error bound. It does not
assume or claim the full compiled Shor outcome theorem.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Shor.OutcomeCompilationBudget

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open scoped Matrix.Norms.L2Operator

qppm_compilation_def target from "FormalRV/Examples/Shor/Shor.qppm" for "program"

def rotationError : SExpr :=
  .idx "synthEps" (.add (.sub (.var "rv_i") (.var "rv_s")) (.lit 2))

def quantumExpr : SExpr :=
  .sum "rv_i" (.var "m") (.sum "rv_s" (.var "rv_i")
    (.add rotationError (.add rotationError rotationError)))

theorem quantum_expression_pin : target.ensures.bind Assertion.err = some quantumExpr := rfl

theorem probability_expression_pin :
    target_outcomeError = some (ProbabilityBudgetExpression.conservative quantumExpr) := rfl

def initialWriter : Writer :=
  .tensor
    (.tensor (.ketConst false (.range .q (.lit 0) (.var "m")))
      (.ketE (.app "rev" [.var "bits", .lit 1])
        (.range .q (.var "m") (.add (.var "m") (.var "bits")))))
    (.ketConst false (.range .q (.add (.var "m") (.var "bits")) (.var "dim")))

def initial : Assertion := { ket := .w initialWriter }

theorem initial_pin : target.assumes = some initial := rfl

theorem initial_is_basis : isBasisWriter initialWriter = true := rfl

def eventPredicate : SProp' :=
  .cmp .eq
    (.app "ofPost" [.var "a", .var "N",
      .app "rev" [.var "m", .bandRead .c (.lit 0) (.var "m") (.lit 1)], .var "m"])
    (.var "r")

def sourceLowerBound : SExpr :=
  .div (.mul (.lit 4) (.exp (.neg (.lit 2))))
    (.mul (.pow .pi (.lit 2)) (.pow (.ilog2 (.var "N")) (.lit 4)))

theorem outcome_predicate_pin :
    target.outcomes = .prPred eventPredicate .ge sourceLowerBound := rfl

theorem event_bands : eventPredicate.cBands = [(.lit 0, .var "m")] := by
  simp [eventPredicate, SProp'.cBands, SExpr.cBands]

theorem event_width (fuel : Nat) (c : Ctx) (m : Nat)
    (hm : c.lookupVar "m" = (m : ℂ)) :
    eventWidth target_defs fuel c eventPredicate = m := by
  simp [eventWidth, event_bands, SExpr.evalF, hm, toN, toI]

theorem event_widths_fit (fuel : Nat) (c : Ctx) (dim m : Nat)
    (hm : c.lookupVar "m" = (m : ℂ)) (hmd : m ≤ dim) :
    OutcomeBudget.eventWidthsFit target_defs fuel c dim target.outcomes := by
  rw [outcome_predicate_pin]
  change eventWidth target_defs fuel c eventPredicate ≤ dim
  rw [event_width fuel c m hm]
  exact hmd

theorem input_norm_le (fuel : Nat) (c : Ctx) (dim : Nat) :
    ‖inputDensity target_defs fuel c dim initial‖ ≤ 1 :=
  OutcomeBudget.inputDensity_norm_le target_defs fuel c dim initial initialWriter rfl
    initial_is_basis

theorem printed_budget_value (fuel : Nat) (c : Ctx) (dim : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    budgetValue target_defs fuel c target_outcomeError =
      (2 : ℝ) ^ (2 * dim) * (SExpr.evalF target_defs fuel c quantumExpr).re := by
  rw [probability_expression_pin]
  exact ProbabilityBudgetExpression.conservative_value target_defs fuel c dim hd quantumExpr

/-- All numeric factors are justified from the actual target row. The remaining quantum-error
bound, actual execution certificates, and preserved readout records belong to compilation. -/
theorem printed_budget_covers (fuel : Nat) (c : Ctx) (dim m : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hm : c.lookupVar "m" = (m : ℂ))
    (hmd : m ≤ dim) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ε ≤ (SExpr.evalF target_defs fuel c quantumExpr).re) :
    OutcomeTransfer.factor target_defs fuel c dim target.outcomes * ε *
      ‖inputDensity target_defs fuel c dim initial‖ ≤
        budgetValue target_defs fuel c target_outcomeError := by
  rw [printed_budget_value fuel c dim hd]
  exact (OutcomeBudget.conservative_probability_budget target_defs fuel c dim initial
    initialWriter rfl initial_is_basis target.outcomes
    (event_widths_fit fuel c dim m hm hmd) ε hε).trans
      (mul_le_mul_of_nonneg_left he (pow_nonneg (by norm_num) _))

theorem printed_budget_wellFormed (fuel : Nat) (c : Ctx) (dim : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hbound : "dim" ∈ c.vars.map Prod.fst)
    (he : budgetWellFormed target_defs fuel c (some quantumExpr)) :
    budgetWellFormed target_defs fuel c target_outcomeError := by
  rw [probability_expression_pin]
  exact ProbabilityBudgetExpression.conservative_wellFormed target_defs fuel c dim hd hbound
    quantumExpr he

#verify_clean probability_expression_pin
#verify_clean initial_pin
#verify_clean outcome_predicate_pin
#verify_clean event_width
#verify_clean printed_budget_covers
#verify_clean printed_budget_wellFormed

end FormalRV.Examples.Shor.OutcomeCompilationBudget
