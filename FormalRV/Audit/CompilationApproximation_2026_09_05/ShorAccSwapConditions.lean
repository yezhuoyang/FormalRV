import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapDraft

/-! Admission for the strided accumulator-to-multiplier swap loop. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (bits control : Nat) : VarEnv :=
  [("bits", bits), ("__cw", control), ("__anc", 0)]

theorem conditions (dim D R M bits control : Nat)
    (hdata : 3 + 3 * bits ≤ D) (hc : control < D)
    (hctrl : control < 3 ∨ 3 + 3 * bits ≤ control)
    (hanc : D + 61 * bits ≤ R) (hrec : R + 183 * bits ≤ M) (hfit : M < dim) :
    (draft dim D R M).conditions (parameters bits control) := by
  qppm_solve_closed [context, parameters, args, GExpr.subst]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((draft dim D R M).bounds env).error = 0 :=
  (draft dim D R M).error_zero (by qppm_kernel_rfl) env

#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap
