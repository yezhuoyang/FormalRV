import FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedReadoutResourcesSSA
import FormalRV.QParamSpecPPM.SavedResourceCertificate
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! The real Cain/Xu readout can use the same specification context as the semantic proof,
including the implicit dimension and nonintegral error arrays. No target count is assumed. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LocalResourceContext

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open GeneratedGuardedReadout
open ResourceExpressions

noncomputable def specContext (dim w nm base rec cb : Nat) : Ctx :=
  { vars := (Obligation.ctxOfEnv dim (parameters w nm base rec cb)).vars,
    arrs := [("synthEps", fun _ ↦ (1 : ℂ)/64), ("sourceEps", fun _ ↦ (1 : ℂ)/32)] }

theorem semantic_context (dim w nm base rec cb : Nat) :
    ApproximateObligation.ContextFor dim (parameters w nm base rec cb) []
      (specContext dim w nm base rec cb) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro name hn
    simp only [parameters, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      simp [specContext, Obligation.ctxOfEnv, parameters, Ctx.lookupVar, nexpr_eval]
  · simp

theorem count_inputs (sc : Ctx) (w nm base rec cb : Nat)
    (hw : sc.lookupVar "wExp" = (w : ℂ)) (hn : sc.lookupVar "numMults" = (nm : ℂ)) :
    ResourceInputs (parameters w nm base rec cb) [] sc cain_target.body := by
  simp [cain_target, ResourceInputs, IndexInputs, parameters, nexpr_eval, hw, hn]

/-- Only the two actual count parameters are supplied to the reusable emitter theorem. -/
theorem generated_counts_local (de : DefEnv) (fuel : Nat) (sc : Ctx)
    (w nm base rec cb : Nat) (hw : sc.lookupVar "wExp" = (w : ℂ))
    (hn : sc.lookupVar "numMults" = (nm : ℂ)) :
    generatedCounts.Value de fuel sc
      (ResourceUsage.reserved (parameters w nm base rec cb) [] cain_target.body) :=
  (derive_value_local _ _ counts_generated de fuel _ [] sc
    (count_inputs sc w nm base rec cb hw hn)).2

theorem real_errors_do_not_block_counts (de : DefEnv) (fuel dim w nm base rec cb : Nat) :
    generatedCounts.Value de fuel (specContext dim w nm base rec cb)
      (ResourceUsage.reserved (parameters w nm base rec cb) [] cain_target.body) := by
  apply generated_counts_local <;>
    simp [specContext, Obligation.ctxOfEnv, parameters, Ctx.lookupVar]

/-- This same valid semantic context cannot satisfy the old global array requirement. -/
theorem global_context_is_too_strong (dim w nm base rec cb : Nat) :
    ¬ IndexContext (parameters w nm base rec cb) [] (specContext dim w nm base rec cb) := by
  intro h
  have he := h.arrays "synthEps" 0
  norm_num [specContext, Ctx.lookupArr, nexpr_eval] at he

theorem count_scope (w nm base rec cb : Nat) :
    CountScope ((parameters w nm base rec cb).map Prod.fst) [] cain_target.body := by
  simp [CountScope, IndexScope, cain_target, parameters, FormalRV.Symbolic.NExpr.freeVars, FormalRV.Symbolic.NExpr.arrSyms]

/-- The source semantic context is reused directly; only syntactic coverage is discharged. -/
theorem from_semantic_context (de : DefEnv) (fuel dim w nm base rec cb : Nat) (sc : Ctx)
    (hc : ApproximateObligation.ContextFor dim (parameters w nm base rec cb) [] sc) :
    generatedCounts.Value de fuel sc
      (ResourceUsage.reserved (parameters w nm base rec cb) [] cain_target.body) :=
  (derive_value_contextFor _ _ counts_generated de fuel dim _ [] sc hc
    (count_scope w nm base rec cb)).2

def actualStage : ProductionSavedFrontend.Stage (GeneratedGuardedReadout.context 31 6 2)
    [] cain_target.body :=
  (ProductionSavedFrontend.stage (GeneratedGuardedReadout.context 31 6 2) []
    cain_target.body).get (by rfl)

theorem same_semantic_stage : actualStage = (generated 31 6 2).target := rfl

def compiler : SExpr := .idx "synthEps" (.lit 0)
def inherited : SExpr := .idx "sourceEps" (.lit 0)

def column : AuthoredResourceColumn.Column :=
  ((GeneratedResourceColumn.emit actualStage.out actualStage.width (.lit 6) compiler).toOption).get
    (by rfl)

theorem column_generated :
    GeneratedResourceColumn.emit actualStage.out actualStage.width (.lit 6) compiler =
      .ok column := rfl

theorem column_inputs (sc : Ctx) (w nm base rec cb : Nat)
    (hw : sc.lookupVar "wExp" = (w : ℂ)) (hn : sc.lookupVar "numMults" = (nm : ℂ)) :
    GeneratedResourceColumn.Inputs (parameters w nm base rec cb) [] sc
      actualStage.out actualStage.width (.lit 6) := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · qppm_reduce_resource_syntax
    simp [ResourceInputs, IndexInputs, parameters, nexpr_eval, hw, hn]
  · change IndexInputs _ _ _ (.mul (.sub (.mul (.var "numMults") (.var "wExp")) (.lit 0))
      (.lit 3))
    simp [IndexInputs, parameters, nexpr_eval, hw, hn]
  · qppm_reduce_resource_syntax
    simp [IndexInputs, parameters, nexpr_eval, hw, hn]

theorem column_from_semantic_context (dim w nm base rec cb : Nat) (sc : Ctx)
    (hc : ApproximateObligation.ContextFor dim (parameters w nm base rec cb) [] sc) :
    GeneratedResourceColumn.Inputs (parameters w nm base rec cb) [] sc
      actualStage.out actualStage.width (.lit 6) := by
  apply column_inputs_contextFor hc
  all_goals qppm_reduce_resource_syntax
  all_goals simp [CountScope, IndexScope, parameters, FormalRV.Symbolic.NExpr.freeVars, FormalRV.Symbolic.NExpr.arrSyms]

theorem complete_generated_column (de : DefEnv) (fuel dim w nm base rec : Nat) :
    AuthoredResourceColumn.CorrectAt column de fuel (specContext dim w nm base rec 0)
        actualStage.out actualStage.width (.lit 6) (parameters w nm base rec 0) [] ∧
      (∀ choose, (ResourceUsage.costAt false choose (parameters w nm base rec 0) []
        actualStage.out).LE (column.cost de fuel (specContext dim w nm base rec 0))) ∧
      (∀ r, (SSAReservation.writes r (parameters w nm base rec 0) [] actualStage.out).Nodup ∧
        ∀ x ∈ SSAReservation.writes r (parameters w nm base rec 0) [] actualStage.out,
          x < (SSAReservation.width r actualStage.out).eval (parameters w nm base rec 0) []) := by
  have hi := column_from_semantic_context dim w nm base rec 0 _
    (semantic_context dim w nm base rec 0)
  have hs : ∀ r, SSAReservation.conditions r (parameters w nm base rec 0) [] 0 actualStage.out := by
    intro r
    qppm_reduce_resource_syntax
    cases r <;> simp [SSAReservation.conditions, SSAReservation.width, SSAReservation.destination,
      ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
      parameters, nexpr_eval]
  exact (actualStage.resource_column_local (.lit 6) compiler column column_generated de fuel
    (parameters w nm base rec 0) (specContext dim w nm base rec 0) hi hs).2.2

/-- The original zero-error compilation permits this conservative positive compiler budget;
this inequality uses its proved bound, not the zero residual of resource derivation. -/
theorem compiler_budget (w nm base rec cb : Nat) :
    ((generated 31 6 2).draft.bounds (parameters w nm base rec cb)).error ≤
      (SExpr.evalF [] 64 (specContext 31 w nm base rec cb) column.synthEps).re := by
  rw [(generated 31 6 2).draft.error_zero rfl (parameters w nm base rec cb)]
  change 0 ≤ (SExpr.evalF [] 64 (specContext 31 w nm base rec cb) compiler).re
  norm_num [compiler, evalF_idx_any, evalF_lit_any, specContext, Ctx.lookupArr, toN, toI_natCast]

theorem inherited_array_error (source : Assertion) (hs : source.err = some inherited)
    (dim w nm base rec cb : Nat) :
    ApproximateSpec.errorValue [] 64 (specContext dim w nm base rec cb)
      (SpecErrorEmission.assertion (SpecErrorEmission.compilerOption compiler) (.lit 2) source) =
        (5 : ℝ)/64 := by
  rw [GeneratedResourceColumn.total_error_local _ _ _ _ _ column_generated [] 64
    (specContext dim w nm base rec cb) source (.lit 2) (by simp [evalF_lit_any])]
  change (SExpr.evalF [] 64 (specContext dim w nm base rec cb) compiler).re + _ = _
  norm_num [compiler, inherited, ApproximateSpec.errorValue, hs, evalF_idx_any, evalF_lit_any,
    specContext, Ctx.lookupArr, toN, toI_natCast, List.find?_cons]
  norm_num [toI]
  norm_num [show ("synthEps" == "sourceEps") = false by decide]

theorem wrong_parameter_rejected (sc : Ctx) (w nm base rec cb : Nat)
    (hw : sc.lookupVar "wExp" ≠ (w : ℂ)) :
    ¬ ResourceInputs (parameters w nm base rec cb) [] sc cain_target.body := by
  intro h
  exact hw (by simpa [cain_target, ResourceInputs, IndexInputs, parameters, nexpr_eval] using h.2.1.2)

#verify_clean semantic_context
#verify_clean count_inputs
#verify_clean generated_counts_local
#verify_clean real_errors_do_not_block_counts
#verify_clean global_context_is_too_strong
#verify_clean count_scope
#verify_clean from_semantic_context
#verify_clean same_semantic_stage
#verify_clean column_generated
#verify_clean column_inputs
#verify_clean column_from_semantic_context
#verify_clean complete_generated_column
#verify_clean compiler_budget
#verify_clean inherited_array_error
#verify_clean wrong_parameter_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.LocalResourceContext
