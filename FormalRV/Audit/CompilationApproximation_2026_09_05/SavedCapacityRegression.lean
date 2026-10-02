import FormalRV.Audit.CompilationApproximation_2026_09_05.ReadBeforeWrite
import FormalRV.QParamSpecPPM.SavedCapacity

/-! The existing positive semantic instance and its generated column admit the very same
physical layout. Increasing the trip count without increasing capacity is rejected. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.SavedCapacityRegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr)
open GeneratedGuardedReadout LocalResourceContext

theorem embedding_value (w nm base rec cb : Nat) :
    SExpr.evalF [] 64 (specContext 31 w nm base rec cb) column.embedding =
      ((6 + 12*(nm*w) + 1 : Nat) : ℂ) := by
  have hi := column_from_semantic_context 31 w nm base rec cb _
    (semantic_context 31 w nm base rec cb)
  have he := (GeneratedResourceColumn.correctAt_local _ _ _ _ _ column_generated [] 64
    (parameters w nm base rec cb) [] (specContext 31 w nm base rec cb) hi).2.2.2.2.2.2.2.2.2
  rw [he]
  qppm_reduce_resource_syntax
  simp [parameters, nexpr_eval]
  ring

theorem positive_fit : toN (SExpr.evalF [] 64 (specContext 31 1 2 0 2 4) column.embedding) ≤ 31 := by
  rw [embedding_value]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  decide

theorem actual_layout :
    (∀ a < actualStage.width.eval (parameters 1 2 0 2 4) [], 6+a < 12) ∧
      (∀ r < (ToCirc.mWidth actualStage.out).eval (parameters 1 2 0 2 4) [], 12+r < 30) ∧
      30 < 31 := by
  apply actualStage.capacity_admission (.lit 6) compiler column column_generated [] 64
    (parameters 1 2 0 2 4) (specContext 31 1 2 0 2 4)
    (column_from_semantic_context 31 1 2 0 2 4 _ (semantic_context 31 1 2 0 2 4)) positive_fit
  all_goals qppm_reduce_resource_syntax
  all_goals norm_num [context, ToCirc.mWidth, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, parameters, nexpr_eval]
  all_goals decide

theorem larger_program_rejected :
    ¬ toN (SExpr.evalF [] 64 (specContext 31 1 3 0 3 6) column.embedding) ≤ 31 := by
  rw [embedding_value]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  decide

#verify_clean embedding_value
#verify_clean positive_fit
#verify_clean actual_layout
#verify_clean larger_program_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.SavedCapacityRegression
