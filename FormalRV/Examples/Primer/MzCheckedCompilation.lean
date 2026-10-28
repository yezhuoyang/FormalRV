import FormalRV.Examples.Primer.MzCompilerCertificate
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation
import FormalRV.QParamSpecPPM.CompilationClauses.OutcomeTransfer
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface

/-!
# Primer measurement/reset gadget through the compilation checker

This module runs the parsed Primer measurement/reset gadget through the full compilation checker. The
exact source quantum proof is reused. Its optional source outcome proof names the actual parsed source
row and actual source command; target outcomes follow by compiler correctness (`verified`,
`outcome_conditions`, with the raw model `rawModel` and `raw_realizes`).

## Exact and printed rows

The artifact's `mz` row prints `within ||Tr_anc(.)||_1 <= 2 * (L_mz)` and its two `=` outcomes as four
relaxed one-sided bounds. The checker here is the exact (noiseless) compilation checker, so its target
is the exact row: `checkedTarget` is the source's `spec mz:` read in the artifact's definitions
(`qppm_source_row_def`, the same four constants `qppm_compilation_def` declares), and
`checkedTarget_transport` proves in the kernel that the row the artifact prints is that row transported
with `mz`'s own logical-error term.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.MzCheckedCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateObligation
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Primer.MzCompilerCertificate

qppm_source_row_def checkedTarget from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "mz"

theorem declared_checks : checkedTarget_checks = CompilationChecks.all := rfl
theorem preserved_clauses : SameClauses mzReq checkedTarget := by constructor <;> rfl

open FormalRV.Descent.Passes in
theorem checkedTarget_transport :
    SpecText.transportRow (SpecText.Row.ofBlock checkedTarget none) "mz" none
      (some (SpecText.gadgetLterm "mz" ["q0", "cb"])) = some checkedTarget_artifact := by
  qppm_kernel_rfl

def finalCursor : Cursor := ⟨.lit 0, []⟩
def placement : Placement := ⟨.lit 0, .lit 0, .add r (.lit 1), .lit 0⟩

def rawCirc : Circ :=
  .seq (.measure (.add (.lit 0) q) r)
    (.cif r (.seq .skip (.X (.add (.lit 0) q))))

noncomputable def rawModel (dim Q CB : Nat) : BaseCom dim :=
  Com.useq (MeasurementCapsule.command dim Q CB)
    (Com.meas CB (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip)

theorem rawModel_channel (dim Q CB : Nat) (ρ : DensityMat dim) :
    c_eval (rawModel dim Q CB) ρ = c_eval (model dim Q CB) ρ := by
  simp only [rawModel, model, MeasurementCapsule.command, c_eval_useq, c_eval_meas, c_eval_skip]

theorem raw_realizes (dim Q CB theta phaseNum phaseDen : Nat) :
    Realizes Synthesis.truncate [] 0 placement finalCursor finalCursor [] dim
      (runEnv Q CB theta phaseNum phaseDen) rawTarget (model dim Q CB) := by
  refine ⟨rawTarget, rfl, rawCirc, rawModel dim Q CB, rfl, ?_, rawModel_channel dim Q CB⟩
  simp [rawCirc, rawModel, MeasurementCapsule.command, Circ.toBaseCom, q, r, nexpr_eval, runEnv]

theorem context_correct (dim Q CB theta phaseNum phaseDen : Nat) :
    ContextFor dim (runEnv Q CB theta phaseNum phaseDen) []
      (specCtx dim Q CB theta phaseNum phaseDen) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro name hn
    have hne : name ≠ "dim" := by
      simp only [runEnv, List.map, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
    exact Obligation.ctxOfEnv_lookupVar dim (runEnv Q CB theta phaseNum phaseDen) [] name hne.symm
  · simp

theorem raw_inputs (Q CB theta phaseNum phaseDen : Nat) :
    policyProgramInputsBound Synthesis.truncate (runEnv Q CB theta phaseNum phaseDen) []
      sourceBody [] 0 (.lit 0) (.lit 0) (.add r (.lit 1)) rawTarget := by
  refine ⟨?_, ?_⟩
  · change sourceBody.wellScoped ["q0", "cb", "theta", "phaseNum", "phaseDen"] [] = true
    decide
  · intro gs body hg hb
    have hgs : gs = [] := (Option.some.inj hg).symm
    subst gs
    have hbody : body = rawTarget := (Option.some.inj hb).symm
    subst body
    intro c hc
    have hp : toCircFreshInlined [] 0 (.lit 0) (.lit 0) (.add r (.lit 1)) rawTarget =
        some rawCirc := rfl
    rw [hp] at hc
    cases Option.some.inj hc
    change rawCirc.wellScoped ["q0", "cb", "theta", "phaseNum", "phaseDen"] [] = true
    decide

noncomputable def witness (dim Q CB theta phaseNum phaseDen fuel : Nat) : Witness dim where
  source := sourceBody
  target := rawTarget
  sourceSpec := mzReq
  targetSpec := checkedTarget
  defs := checkedTarget_defs
  specFuel := fuel
  context := specCtx dim Q CB theta phaseNum phaseDen
  env := runEnv Q CB theta phaseNum phaseDen
  arrays := []
  sourceGadgets := []
  sourceFuel := 0
  policy := Synthesis.truncate
  rawGadgets := []
  gadgets := []
  targetFuel := 0
  ancBase := .lit 0
  recordBase := .lit 0
  measurementAnc := .add r (.lit 1)
  after := finalCursor
  pending := finalRun
  sourceModel := model dim Q CB
  targetModel := model dim Q CB
  junk := fun _ ↦ id
  clean := fun _ ↦ []
  error := fun _ ↦ 0
  data := List.range dim

theorem verified (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 1 ≤ dim) (hQR : Q + 1 ≤ CB) :
    Verified (witness dim Q CB theta phaseNum phaseDen fuel) checkedTarget_checks := by
  refine ⟨by rw [declared_checks]; exact CompilationChecks.emitted_complete, ?_⟩
  intro k _
  cases k with
  | sourceSpec => exact source_spec _ fuel dim Q CB theta phaseNum phaseDen hCB hQR
  | parameterBindings =>
      exact ⟨context_correct dim Q CB theta phaseNum phaseDen, raw_inputs Q CB theta phaseNum phaseDen⟩
  | executionPins =>
      exact ⟨raw_compilation, rfl, source_pin dim Q CB theta phaseNum phaseDen,
        raw_realizes dim Q CB theta phaseNum phaseDen⟩
  | preservedClauses => exact preserved_clauses
  | localCompilation =>
      simpa [q, r, nexpr_eval, runEnv] using certificate dim
        (runEnv Q CB theta phaseNum phaseDen) (by simpa [q, nexpr_eval, runEnv] using
          (show Q < dim by omega))
  | cleanResources => exact cleanOn_nil _
  | localFrame => exact ⟨frameClosed_id _ _ _, cleanOn_nil _, fun _ ↦ rfl⟩
  | errorBudget =>
      change errorWellFormed _ _ _ { ket := .w (.ketConst false (.one .q (.var "q0"))) } ∧
        (0 : ℝ) ≤ errorValue _ _ _ { ket := .w (.ketConst false (.one .q (.var "q0"))) }
      simp [errorWellFormed, errorArraysBound, errorInputsSupplied, errorValue]

theorem outcome_conditions (dim Q CB theta phaseNum phaseDen fuel : Nat) :
    OutcomeTransfer.conditions (witness dim Q CB theta phaseNum phaseDen fuel) none := by
  change ApproximateOutcomes.budgetWellFormed _ _ _ none ∧ _ ∧ _
  refine ⟨ApproximateOutcomes.budgetWellFormed_none _ _ _, ?_, ?_⟩
  · exact ⟨by simp [ApproximateOutcomes.readoutsClose, witness],
      by simp [ApproximateOutcomes.readoutsClose, witness]⟩
  · rw [ApproximateOutcomes.budgetValue_none]
    simp [witness]

/-- Both target semantic columns follow from the local compiler proof and the source's
already-established outcome specification. Record origin is zero, explicitly pinned above. -/
theorem raw_semantic_spec (dim Q CB theta phaseNum phaseDen fuel : Nat)
    (hCB : CB + 1 ≤ dim) (hQR : Q + 1 ≤ CB)
    (hsource : specOutcomesOf mzReq checkedTarget_defs fuel
      (specCtx dim Q CB theta phaseNum phaseDen) dim (model dim Q CB)) :
    ∃ actual : BaseCom dim,
      Synthesis.denote Synthesis.truncate [] 0 [] dim (.lit 0) (.lit 0) (.add r (.lit 1))
        (runEnv Q CB theta phaseNum phaseDen) rawTarget = some actual ∧
      approxSpecTriple checkedTarget checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim actual ∧
      ApproximateOutcomes.approxSpecOutcomesOf checkedTarget none checkedTarget_defs fuel
        (specCtx dim Q CB theta phaseNum phaseDen) dim actual :=
  OutcomeTransfer.semantic_spec_of_verified
    (verified dim Q CB theta phaseNum phaseDen fuel hCB hQR) none hsource
    (outcome_conditions dim Q CB theta phaseNum phaseDen fuel)

#verify_clean FormalRV.Examples.Primer.MzCheckedCompilation.verified
#verify_clean FormalRV.Examples.Primer.MzCheckedCompilation.raw_semantic_spec
#verify_clean FormalRV.Examples.Primer.MzCheckedCompilation.checkedTarget_transport

end FormalRV.Examples.Primer.MzCheckedCompilation

