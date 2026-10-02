import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractMiddle

/-! Physical admission for the renamed adder after masked preparation. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem middle_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 687 * bits + 21 ≤ R) (hrec : R + 2061 * bits + 63 ≤ M) (hfit : M < dim) :
    (middle dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, carryArgs, ShorCarryChain.args,
    ShorCarryChain.cell, GExpr.subst]

#verify_clean middle_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract
