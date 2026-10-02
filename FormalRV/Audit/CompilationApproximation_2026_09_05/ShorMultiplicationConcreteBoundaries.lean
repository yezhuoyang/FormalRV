import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorMultiplicationMasked (parameters)

theorem record_step (dim D R M bits N a control scratch : Nat) :
    (recordStep dim D R M).eval (parameters bits N a control scratch 0 0 0 0) [] =
      2868 * bits + 189 := by
  qppm_expose_compiler_syntax
  simp [parameters, nexpr_eval, ShorLocalCallees.context,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> ring_nf <;> omega

theorem body_lower (dim D R M bits N a control scratch w : Nat) :
    (body dim D R M).lo (("w", w) :: parameters bits N a control scratch 0 0 0 0) =
      R + (2868 * bits + 189) * w := by
  qppm_expose_compiler_syntax
  simp [parameters, nexpr_eval, ShorLocalCallees.context,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> ring_nf <;> omega

theorem body_upper (dim D R M bits N a control scratch w : Nat) :
    (body dim D R M).hi (("w", w) :: parameters bits N a control scratch 0 0 0 0) =
      R + (2868 * bits + 189) * (w + 1) := by
  qppm_expose_compiler_syntax
  simp [parameters, nexpr_eval, ShorLocalCallees.context,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> ring_nf <;> omega
  all_goals omega

#verify_clean record_step
#verify_clean body_lower
#verify_clean body_upper
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
