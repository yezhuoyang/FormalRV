import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
import FormalRV.QParamSpecPPM.ClosedProductionConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem body_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hs : (GExpr.var "s").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 61 ≤ R)
    (hrec : R + record.eval env [] + 183 ≤ M) (hfit : M < dim) :
    (body dim D R M cmap off site record).packet.conditions env := by
  change (ProductionDraft.run (context dim D R M) 30 ⟨record, cmap⟩ off site source).conditions env
  qppm_prepare_closed [context, source, gadget, args, ScopedCallBoundary.sourceBody,
    GExpr.subst, ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]
  all_goals omega

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hs : (GExpr.var "s").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 61 ≤ R)
    (hrec : R + record.eval env [] + 183 ≤ M) (hfit : M < dim) :
    (called dim D R M cmap off site record).packet.conditions env := by
  have h := body_admission dim D R M cmap off site record env hs hdata hanc hrec hfit
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, h⟩

#verify_clean body_admission
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
