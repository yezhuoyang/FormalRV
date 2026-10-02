import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail

/-! Discharged admission for the second carry chain, including all earlier private records. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMajorityChain (parameters)

theorem conditions (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 206 * n ≤ R) (hrec : R + 618 * n ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters n base control scratch) := by
  qppm_solve_closed [context, parameters, ShorCarryChain.args, ShorCarryChain.cell,
    GExpr.subst, entrySite, entryRecord]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderTail
