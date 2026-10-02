import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeLeaf
import FormalRV.QParamSpecPPM.ClosedProductionConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def source : Circ := .CX ShorMCPEncodeLeaf.control
  (.add (.var "bits") ShorShiftedCarry.localControl)

def target : QParamPPMAST := (Circ.toQParamPPMAST source).get (by qppm_kernel_rfl)

def scopedCopy (site : GExpr) :=
  (ScopedCalls.inlineAt ShorCompileStages.resolvedGs 152 site [] target).get
    (by qppm_kernel_rfl)

def scope (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 152 ⟨site, []⟩ target where
  out := (scopedCopy site).1
  after := ⟨(scopedCopy site).2.1, (scopedCopy site).2.2⟩
  records := ToCirc.mWidth (scopedCopy site).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :=
  CertifiedPacket.run (ctx := context dim D R M) (sf := 43)
    (r0 := ⟨record, cmap⟩) (off := off) (src := source) site (scope site)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 3 ≤ R)
    (hrec : R + record.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record).packet.conditions env := by
  qppm_prepare_closed [context, source, ShorMCPEncodeLeaf.control,
    ShorShiftedCarry.localControl]
  all_goals omega

#verify_clean scope
#verify_clean certificate
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopy
