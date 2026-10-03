import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
attribute [local irreducible] ShorPrintedMCPEncodeLoop.certificateAt

theorem physical_admission (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "r" ∉ off.freeVars []) (hs : "r" ∉ site.freeVars [])
    (hr : "r" ∉ record.freeVars [])
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 61 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 183 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called dim D R M cmap off site record hs).packet.conditions env := by
  have h := ShorPrintedMCPEncodeLoop.physical_admission dim D R M cmap off site record env
    ho hs hr hdata hanc hrec hfit
  have hc : (reverseCalled dim D R M cmap off site record hs).packet.conditions env := by
    unfold reverseCalled
    exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
      by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, h⟩
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, hc⟩

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
