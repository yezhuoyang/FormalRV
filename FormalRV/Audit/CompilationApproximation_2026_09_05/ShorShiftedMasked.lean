import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceSummaries
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
import FormalRV.QParamSpecPPM.CertifiedPacket

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorMaskedInstance

def operands (value : GExpr) : Operands :=
  ⟨.var "bits", .lit 2, value,
    .add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.var "w"),
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch⟩

theorem hygiene (value : GExpr) (hv : "b" ∉ value.freeVars []) : Hygiene (operands value) := by
  simp [Hygiene, args, operands, ShorShiftedCarry.localControl,
    ShorShiftedCarry.localScratch, FormalRV.Symbolic.NExpr.freeVars, hv]

noncomputable def certificate (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) :=
  let hy : loopLayoutOK "b" (.lit 0) site (.lit 21) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  CertifiedPacket.ofSummaries
    (called (standard 23 cmap) (operands value) dim D R M off site record hy (hygiene value hv) hs)
    (calledSummary (standard 23 cmap) (operands value) site hy (hygiene value hv) hs)
    (calledAllocation (standard 23 cmap) (operands value) dim D R M off site record hy
      (hygiene value hv) hs)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean hygiene
#verify_clean certificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
