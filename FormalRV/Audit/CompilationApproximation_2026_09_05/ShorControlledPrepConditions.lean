import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrepDraft
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! Actual controlled preparation leaves, including their symbolic loops and parameter branches.
Control wires are explicitly separated from the addressed data interval. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

theorem conditions (kind : Kind) (dim D R M bits base cst flag control : Nat)
    (hdata : base + 2 * bits + 1 ≤ D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + pitch kind * bits ≤ R)
    (hrec : R + (3 * pitch kind) * bits ≤ M) (hfit : M < dim) :
    (draft kind dim D R M).conditions (parameters bits base cst flag control) := by
  cases kind
  all_goals qppm_solve_closed [context, parameters, args, pitch, gadget, GExpr.subst]

#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep
