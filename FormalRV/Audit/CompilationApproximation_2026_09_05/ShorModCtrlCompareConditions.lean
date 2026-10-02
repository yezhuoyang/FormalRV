import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareStages

/-! Admission of the complement-masked preparation and reused carry stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem prefix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : ctrl < D) (hc : control < D)
    (hxc : ctrl ≠ control)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 729 * bits + 21 ≤ R) (hrec : R + 2187 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, args, complement, GExpr.subst,
    ShorMaskedFamily.args, ShorMaskedFamily.cell, ShorMaskedFamily.wire,
    ScopedRunAllocation.empty_preparations]

theorem majority_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 832 * bits + 21 ≤ R) (hrec : R + 2496 * bits + 63 ≤ M) (hfit : M < dim) :
    (majority dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, ShorCondAdd.carryArgs, ShorCarryChain.args,
    ShorCarryChain.cell, GExpr.subst]

#verify_clean prefix_conditions
#verify_clean majority_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
