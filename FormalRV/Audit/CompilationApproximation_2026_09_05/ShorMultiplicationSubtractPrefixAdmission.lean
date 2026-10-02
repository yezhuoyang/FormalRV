import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractAssembly

/-! Admission of the subtraction preparation at the comparison's actual output state. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem prefix_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hfc : control ≠ 1) (hanc : D + site + 481 * bits + 21 ≤ R)
    (hrec : R + record + 1443 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, operands, ShorModSubtract.complement,
    ShorMaskedInstance.args, ShorMaskedInstance.cell, ShorMaskedInstance.guard,
    GExpr.subst, ScopedRunAllocation.empty_preparations]

#verify_clean prefix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
