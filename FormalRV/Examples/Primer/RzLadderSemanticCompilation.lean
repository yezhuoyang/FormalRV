import FormalRV.Examples.Primer.RzLadderCheckedCompilation
import FormalRV.QParamSpecPPM.SemanticCompilationWithRecords

/-! The actual parametric approximate ladder also satisfies the checker that includes outcomes.
Its source outcome clause is `none`; the quantum approximation remains nonzero and is obtained
from the already proved source algorithm and the local truncation certificates. -/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.RzLadderSemanticCompilation

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.Examples.Primer.RzLadderCheckedCompilation
open scoped Matrix.Norms.L2Operator

qppm_compilation_def parsedTarget from "FormalRV/Examples/Primer/primer.qppm" for "rzLadder"

theorem parsed_spec : parsedTarget = checkedTarget := rfl
theorem parsed_checks : parsedTarget_checks = checkedTarget_checks := rfl
theorem parsed_outcome_budget : parsedTarget_outcomeError = none := rfl

theorem verified (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    SemanticCompilation.Verified (witness dim q n j fuel ab mb ma)
      parsedTarget_outcomeError parsedTarget_checks := by
  have hv := RzLadderCheckedCompilation.verified dim q n j fuel hq ab mb ma
  refine ⟨hv.1, ?_⟩
  intro k hk
  refine ⟨hv.2 k hk, ?_⟩
  cases k with
  | sourceSpec =>
    change specOutcomesOf FormalRV.QParamSpec.CorpusPrimer.rzLadderReq
      checkedTarget_defs fuel (RzLadderApproximation.specCtx dim q n j) dim _
    intro _
    trivial
  | localFrame => trivial
  | errorBudget =>
    refine ⟨budgetWellFormed_none _ _ _, ?_⟩
    simp only [witness, checkedTarget,
      OutcomeTransfer.factor, zero_mul, parsed_outcome_budget, budgetValue_none, le_refl]
  | parameterBindings | executionPins | localCompilation | cleanResources | preservedClauses =>
    trivial

/-- The actual printed program and its parsed state and outcome columns are certified together. -/
theorem artifact_spec (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    ∃ actual : BaseCom dim,
      Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
        (RzLadderApproximation.runEnv q n j) RzLadderApproximation.targetBody = some actual ∧
      ApproximateSpec.approxSpecTriple parsedTarget parsedTarget_defs fuel
        (RzLadderApproximation.specCtx dim q n j) dim actual ∧
      approxSpecOutcomesOf parsedTarget parsedTarget_outcomeError parsedTarget_defs fuel
        (RzLadderApproximation.specCtx dim q n j) dim actual := by
  obtain ⟨actual, hd, hq', ho⟩ := (verified dim q n j fuel hq ab mb ma).sound
  change Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
    (RzLadderApproximation.runEnv q n j) RzLadderPendingCertificate.rawTarget = some actual at hd
  rw [RzLadderPendingCertificate.raw_denote] at hd
  cases Option.some.inj hd
  exact ⟨_, RzLadderApproximation.target_denote_pin dim q n j ab mb ma, hq', ho⟩

/-- The full semantic checker also discharges the classical part of `ensures`. -/
theorem verified_full (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    SemanticCompilationWithRecords.Verified (witness dim q n j fuel ab mb ma)
      parsedTarget_outcomeError parsedTarget_checks := by
  apply SemanticCompilationWithRecords.verified_of_source (verified dim q n j fuel hq ab mb ma)
  · change cregHolds _ _ _ _ _ []
    exact fun _ h => False.elim (List.not_mem_nil h)
  · exact ClassicalTransfer.resourceLocal_id _ _ _ _ _

theorem artifact_full_spec (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    ∃ actual : BaseCom dim,
      Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
        (RzLadderApproximation.runEnv q n j) RzLadderApproximation.targetBody = some actual ∧
      ClassicalTransfer.approxFullTriple parsedTarget parsedTarget_defs fuel
        (RzLadderApproximation.specCtx dim q n j) dim actual ∧
      approxSpecOutcomesOf parsedTarget parsedTarget_outcomeError parsedTarget_defs fuel
        (RzLadderApproximation.specCtx dim q n j) dim actual := by
  obtain ⟨actual, hd, hq', ho⟩ := (verified_full dim q n j fuel hq ab mb ma).sound
  change Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma
    (RzLadderApproximation.runEnv q n j) RzLadderPendingCertificate.rawTarget = some actual at hd
  rw [RzLadderPendingCertificate.raw_denote] at hd
  cases Option.some.inj hd
  exact ⟨_, RzLadderApproximation.target_denote_pin dim q n j ab mb ma, hq', ho⟩

#verify_clean FormalRV.Examples.Primer.RzLadderSemanticCompilation.verified
#verify_clean FormalRV.Examples.Primer.RzLadderSemanticCompilation.artifact_spec
#verify_clean FormalRV.Examples.Primer.RzLadderSemanticCompilation.verified_full
#verify_clean FormalRV.Examples.Primer.RzLadderSemanticCompilation.artifact_full_spec

end FormalRV.Examples.Primer.RzLadderSemanticCompilation
