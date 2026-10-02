import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareTailAdmission

/-! Admission for the actual multiplication comparison stages and live resource entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem suffix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hanc : D + site + 956 * bits + 42 ≤ R)
    (hrec : R + record + 2868 * bits + 126 ≤ M) (hfit : M < dim) :
    (prepLast dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, args, operands, ShorMultiplicationMasked.operands,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    GExpr.subst, ScopedRunAllocation.empty_preparations]
  all_goals intros
  all_goals simp [context, parameters, args, operands, ShorMultiplicationMasked.operands,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    FormalRV.Symbolic.NExpr.subst, ScopedRunAllocation.empty_preparations, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
