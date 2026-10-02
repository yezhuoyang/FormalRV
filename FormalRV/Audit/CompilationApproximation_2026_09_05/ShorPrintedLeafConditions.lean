import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedLeafBuild

/-! Saved-syntax certificates for the two exact outer Shor callees. The normalized library
is resolved before the body builder runs, so these certify the printed measurement spelling
and sequence association. The multiplication and QFT calls require their own certificates. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees ShorPrintedReadout

theorem hadamard_conditions (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n ≤ R)
    (hrec : R + 9 * n ≤ M) (hfit : M < dim) :
    (hadamards dim D R M).draft.conditions (ShorLocalCallees.parameters n base) := by
  qppm_prepare_closed [printedContext, context, ShorLocalCallees.parameters, GExpr.subst]

#verify_clean hadamard_conditions

theorem readout_conditions (dim D R M n base rec cb : Nat)
    (hdata : base + n ≤ rec) (hsep : rec + n ≤ cb) (hcb : cb + n ≤ D)
    (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    (readout dim D R M).draft.conditions (readoutParameters n base rec cb) := by
  qppm_prepare_closed [printedContext, context, readoutParameters, GExpr.subst]

#verify_clean readout_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution
