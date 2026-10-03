import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractPrefixAdmission

/-! Admission of the retained adder within multiplication's subtraction stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem middle_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch) (hcs : control ≠ scratch)
    (hanc : D + site + 687 * bits + 21 ≤ R)
    (hrec : R + record + 2061 * bits + 63 ≤ M) (hfit : M < dim) :
    (middle dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, GExpr.subst]
  all_goals intros
  all_goals simp [context, parameters, ShorMultiplicationAdder.args,
    ShorMultiplicationCarry.args, ShorMultiplicationCarry.cell, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

#verify_clean middle_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
