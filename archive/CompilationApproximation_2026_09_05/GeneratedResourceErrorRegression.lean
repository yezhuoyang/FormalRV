import FormalRV.QParamSpecPPM.GeneratedResourceColumn

/-! Generated resource metadata must not erase or double-count inherited approximation. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedResourceErrorRegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr)

def compiler : SExpr := .div (.lit 1) (.lit 64)
def inherited : SExpr := .div (.lit 1) (.lit 32)
def context : Ctx := {}

theorem context_bound : ResourceExpressions.IndexContext [] [] context := by
  constructor <;> intros <;> simp [context, Ctx.lookupVar, Ctx.lookupArr, nexpr_eval]

def column : AuthoredResourceColumn.Column :=
  ((GeneratedResourceColumn.emit .nop (.lit 0) (.lit 4) compiler).toOption).get (by rfl)

theorem generated_column : GeneratedResourceColumn.emit .nop (.lit 0) (.lit 4) compiler =
    .ok column := rfl

theorem all_numeric_fields :
    AuthoredResourceColumn.CorrectAt column [] 64 context .nop (.lit 0) (.lit 4) [] [] :=
  (GeneratedResourceColumn.correctAt _ _ _ _ _ generated_column [] 64 [] [] context
    context_bound).2.2.2

theorem compiler_error_is_separate :
    (SExpr.evalF [] 64 context column.synthEps).re = (1:ℝ)/64 := by
  change (SExpr.evalF [] 64 context compiler).re = _
  norm_num [compiler, SExpr.evalF]

theorem inherited_error_retained (source : Assertion) (hs : source.err = some inherited) :
    ApproximateSpec.errorValue [] 64 context
      (SpecErrorEmission.assertion (SpecErrorEmission.compilerOption compiler) (.lit 2) source) =
      (5:ℝ)/64 := by
  rw [GeneratedResourceColumn.total_error _ _ _ _ _ generated_column [] 64 [] [] context
    context_bound source (.lit 2) (by simp [evalF_lit_any])]
  rw [compiler_error_is_separate]
  norm_num [ApproximateSpec.errorValue, hs, inherited, SExpr.evalF]

theorem erasing_source_error_rejected (source : Assertion) (hs : source.err = some inherited) :
    ¬ ApproximateSpec.errorValue [] 64 context
      (SpecErrorEmission.assertion (SpecErrorEmission.compilerOption compiler) (.lit 2) source) ≤
      (SExpr.evalF [] 64 context column.synthEps).re := by
  rw [inherited_error_retained source hs, compiler_error_is_separate]
  norm_num

#verify_clean context_bound
#verify_clean generated_column
#verify_clean all_numeric_fields
#verify_clean compiler_error_is_separate
#verify_clean inherited_error_retained
#verify_clean erasing_source_error_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedResourceErrorRegression
