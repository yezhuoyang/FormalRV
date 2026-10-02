import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
import FormalRV.QParamSpecPPM.ClosedProductionConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorControlledCarry (Kind)

/-- A carry cell at arbitrary entry expressions, with the actual shifted MCP wires. -/
theorem physical_admission (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hk : (GExpr.var "k").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 103 ≤ R)
    (hrec : R + record.eval env [] + 309 ≤ M) (hfit : M < dim) :
    (certificate kind dim D R M cmap off site record).packet.conditions env := by
  cases kind <;> qppm_prepare_closed [context, args, ShorShiftedCarry.cell,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch, GExpr.subst,
    FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]
  all_goals omega

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
