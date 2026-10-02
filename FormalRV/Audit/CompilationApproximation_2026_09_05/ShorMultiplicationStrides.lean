import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem site_pitch_eval (dim D R M : Nat) (env : VarEnv) :
    (sitePitch dim D R M).eval env [] = 956 * (GExpr.var "bits").eval env [] + 63 := by
  qppm_expose_compiler_syntax
  simp [nexpr_eval, ShorLocalCallees.context, ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> ring_nf <;> omega

theorem record_step_eval (dim D R M : Nat) (env : VarEnv) :
    (recordStep dim D R M).eval env [] = 2868 * (GExpr.var "bits").eval env [] + 189 := by
  qppm_expose_compiler_syntax
  simp [nexpr_eval, ShorLocalCallees.context, ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> ring_nf <;> omega

#verify_clean site_pitch_eval
#verify_clean record_step_eval
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete

