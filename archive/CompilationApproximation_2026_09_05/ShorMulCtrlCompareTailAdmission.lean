import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlComparePrefixAdmission

/-! Admission for the actual multiplication comparison stages and live resource entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem copy_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hfc : control ≠ 1)
    (hanc : D + site + 832 * bits + 42 ≤ R)
    (hrec : R + record + 2496 * bits + 126 ≤ M) (hfit : M < dim) :
    (copyFlag dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, copySource]
  all_goals intros
  all_goals simp [context, parameters, copySource, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

theorem inverse_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch)
    (hanc : D + site + 935 * bits + 42 ≤ R)
    (hrec : R + record + 2805 * bits + 126 ≤ M) (hfit : M < dim) :
    (inverse dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, GExpr.subst]
  all_goals intros
  all_goals simp [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, FormalRV.Symbolic.NExpr.subst, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

#verify_clean copy_conditions
#verify_clean inverse_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
