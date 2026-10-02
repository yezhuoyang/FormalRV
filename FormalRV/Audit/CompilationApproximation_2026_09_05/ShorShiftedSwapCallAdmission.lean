import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
attribute [local irreducible] ShorShiftedSwapLoop.certificateAt

theorem physical_admission (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "s" ∉ off.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "s" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 61 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 183 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called dim D R M cmap off site record hs).packet.conditions env := by
  have h := ShorShiftedSwapLoop.physical_admission dim D R M cmap off site record env
    ho hs hr hdata hanc hrec hfit
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, h⟩

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
