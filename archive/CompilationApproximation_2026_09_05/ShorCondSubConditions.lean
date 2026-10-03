import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubStages

/-! Admission of the complement-constant preparation and reused carry stage. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem prefix_conditions (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 21 * bits ≤ R) (hrec : R + 63 * bits ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M).conditions (parameters bits base N flag control scratch) := by
  qppm_solve_closed [context, parameters, args, complement, GExpr.subst]

theorem middle_conditions (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 227 * bits ≤ R) (hrec : R + 681 * bits ≤ M) (hfit : M < dim) :
    (middle dim D R M).conditions (parameters bits base N flag control scratch) := by
  qppm_solve_closed [context, parameters, ShorCondAdd.carryArgs, ShorCarryChain.args,
    ShorCarryChain.cell, GExpr.subst]

#verify_clean prefix_conditions
#verify_clean middle_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub
