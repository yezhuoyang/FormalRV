import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractMiddleAdmission

/-! Admission of masked cleanup after multiplication's subtraction adder. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem suffix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hfc : control ≠ 1) (hanc : D + site + 708 * bits + 21 ≤ R)
    (hrec : R + record + 2124 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepLast dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, operands, ShorModSubtract.complement,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    GExpr.subst, ScopedRunAllocation.empty_preparations]
  all_goals intros
  all_goals simp [context, parameters, operands, ShorModSubtract.complement,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    nexpr_eval, ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
