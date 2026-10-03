import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareTail

/-! Admission for the actual multiplication comparison stages and live resource entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem prefix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hanc : D + site + 729 * bits + 21 ≤ R)
    (hrec : R + record + 2187 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M cmap).conditions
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

theorem majority_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch)
    (hanc : D + site + 832 * bits + 21 ≤ R)
    (hrec : R + record + 2496 * bits + 63 ≤ M) (hfit : M < dim) :
    (majority dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, GExpr.subst]
  all_goals intros
  all_goals simp [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, FormalRV.Symbolic.NExpr.subst, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

#verify_clean prefix_conditions
#verify_clean majority_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
