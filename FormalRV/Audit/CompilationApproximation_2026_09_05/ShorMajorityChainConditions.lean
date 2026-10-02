import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainDraft

/-! Physical conditions for head-first controlled carry chains with symbolic trip counts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (n base control scratch : Nat) : VarEnv :=
  [("n", n), ("base", base), ("__cw", control), ("__anc", scratch)]

theorem conditions (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 103 * n ≤ R) (hrec : R + 309 * n ≤ M) (hfit : M < dim) :
    (draft dim D R M).conditions (parameters n base control scratch) := by
  qppm_solve_closed [context, parameters, args, cell, GExpr.subst]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((draft dim D R M).bounds env).error = 0 :=
  (draft dim D R M).error_zero (by qppm_kernel_rfl) env

#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain
