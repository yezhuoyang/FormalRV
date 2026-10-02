import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareTail

/-! Physical admission for the carry copy and inverse-majority stages. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem copy_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 832 * bits + 42 ≤ R) (hrec : R + 2496 * bits + 126 ≤ M)
    (hfit : M < dim) :
    (copyFlag dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, copySource]

theorem inverse_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 935 * bits + 42 ≤ R) (hrec : R + 2805 * bits + 126 ≤ M)
    (hfit : M < dim) :
    (inverse dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, ShorCondAdd.carryArgs, ShorCarryChain.args,
    ShorCarryChain.cell, GExpr.subst]

#verify_clean copy_conditions
#verify_clean inverse_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
