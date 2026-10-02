import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorShiftedMultiplierSyntax
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

theorem physical_admission (inverse : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars []) (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars []) (hsw : "w" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + (956 * (GExpr.var "bits").eval env [] + 63) *
      (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + (2868 * (GExpr.var "bits").eval env [] + 189) *
      (GExpr.var "bits").eval env [] ≤ M) (hfit : M < dim) :
    (called inverse dim D R M cmap off site record hsb hsk hsw).packet.conditions env := by
  have h := ShorShiftedMultiplierLoop.physical_admission (value inverse) (.var "N")
    dim D R M cmap off site record env (value_fresh inverse) (by decide)
    hob hok how hsb hsk hsw hrb hrk hrw hdata hanc hrec hfit
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    capture inverse, by qppm_kernel_rfl, by decide, h⟩

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
