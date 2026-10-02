import FormalRV.Examples.Primer.RzLadderPendingCertificate
import FormalRV.QParamSpecPPM.CheckedCompilation

/-! The complete compilation clause set is read from the real Primer artifact. Each clause is
proved for arbitrary ladder parameters. Its error proof comes from the inductive pending
certificate, and its algorithm proof is reused from the already proved source specification. -/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.RzLadderCheckedCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.DJTransport
open FormalRV.Examples.Primer.RzLadderApproximation
open FormalRV.Examples.Primer.RzLadderPendingCertificate

qppm_compilation_def checkedTarget from "FormalRV/Examples/Primer/primer.qppm" for "rzLadder"

theorem parsed_target : checkedTarget = targetSpec := rfl
theorem parsed_definitions : checkedTarget_defs = targetSpec_defs := rfl
theorem declared_checks : checkedTarget_checks = CompilationChecks.all := rfl

noncomputable def witness (dim q n j fuel : Nat) (ab mb ma : GExpr) : Witness dim where
  source := sourceBody
  target := rawTarget
  sourceSpec := FormalRV.QParamSpec.CorpusPrimer.rzLadderReq
  targetSpec := checkedTarget
  defs := checkedTarget_defs
  specFuel := fuel
  context := specCtx dim q n j
  env := runEnv q n j
  arrays := []
  sourceGadgets := []
  sourceFuel := 0
  policy := Synthesis.truncate
  rawGadgets := []
  gadgets := []
  targetFuel := 0
  ancBase := ab
  recordBase := mb
  measurementAnc := ma
  after := finalCursor
  pending := finalRun
  sourceModel := FormalRV.QParam.ExB.rzChainCom dim q
    (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n
  targetModel := skipLoop dim n
  junk := fun _ => id
  clean := fun _ => []
  error := fun _ => (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|)
  data := List.range dim

theorem raw_inputs (q n j : Nat) (ab mb ma : GExpr) :
    ApproximateObligation.policyProgramInputsBound Synthesis.truncate (runEnv q n j) []
      sourceBody [] 0 ab mb ma rawTarget := by
  have h := program_inputs q n j ab mb ma
  refine ⟨h.1, ?_⟩
  intro gs body hg hb
  apply h.2 gs body hg
  simpa only [raw_resolved, resolved_body_pin] using hb

/-- All declarations, including the full data-frame check, are discharged without a new proof
of the source algorithm or an assumed final compilation-error estimate. -/
theorem verified (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    Verified (witness dim q n j fuel ab mb ma) checkedTarget_checks := by
  refine ⟨by rw [declared_checks]; exact CompilationChecks.emitted_complete, ?_⟩
  intro k _
  cases k with
  | sourceSpec => exact source_spec dim q n j fuel hq
  | parameterBindings => exact ⟨context_correct dim q n j, raw_inputs q n j ab mb ma⟩
  | executionPins =>
    exact ⟨raw_compilation, rfl, source_denote_pin dim q n j, raw_realizes dim q n j ab mb ma⟩
  | preservedClauses => exact clauses_preserved
  | localCompilation =>
    exact ladder_certificate dim q n j hq
  | cleanResources => exact cleanOn_nil _
  | localFrame => exact ⟨frameClosed_id _ _ _, cleanOn_nil _, rfl⟩
  | errorBudget =>
    refine ⟨parsed_error_wellFormed dim q n j fuel, ?_⟩
    change (n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|) ≤
      errorValue targetSpec_defs fuel (specCtx dim q n j) targetPost
    rw [parsed_error_value]

/-- Strict parsed proof clauses certify the raw compiler and the printed artifact together. -/
theorem artifact_spec (dim q n j fuel : Nat) (hq : q < dim) (ab mb ma : GExpr) :
    (compilePPM sourceBody).map railNorm = some targetBody ∧
      ∃ actual : BaseCom dim,
        Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j)
          targetBody = some actual ∧
        approxSpecTriple checkedTarget checkedTarget_defs fuel (specCtx dim q n j) dim actual := by
  obtain ⟨_, _, actual, hd, hs⟩ := (verified dim q n j fuel hq ab mb ma).sound
  change Synthesis.denote Synthesis.truncate [] 0 [] dim ab mb ma (runEnv q n j)
    rawTarget = some actual at hd
  rw [raw_denote] at hd
  cases Option.some.inj hd
  exact ⟨artifact_is_compilation, _, target_denote_pin dim q n j ab mb ma, hs⟩

#verify_clean FormalRV.Examples.Primer.RzLadderCheckedCompilation.verified
#verify_clean FormalRV.Examples.Primer.RzLadderCheckedCompilation.artifact_spec

end FormalRV.Examples.Primer.RzLadderCheckedCompilation
