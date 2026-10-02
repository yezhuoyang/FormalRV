import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopDraft

/-! Physical admission for the retained controlled register-reversal loop. The registers
are disjoint intervals and the control lies outside both. No trip count is instantiated. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoop

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (n a b control : Nat) : VarEnv :=
  [("n", n), ("oA", a), ("oB", b), ("__cw", control), ("__anc", 0)]

theorem conditions (dim D R M n a b control : Nat)
    (ha : a + n ≤ D) (hb : b + n ≤ D) (hc : control < D)
    (hab : a + n ≤ b ∨ b + n ≤ a)
    (hca : control < a ∨ a + n ≤ control) (hcb : control < b ∨ b + n ≤ control)
    (hanc : D + 61 * n ≤ R) (hrec : R + 183 * n ≤ M) (hfit : M < dim) :
    (draft dim D R M).conditions (parameters n a b control) := by
  qppm_solve_closed [context, parameters, args, GExpr.subst]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((draft dim D R M).bounds env).error = 0 :=
  (draft dim D R M).error_zero (by qppm_kernel_rfl) env

#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoop
