import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareTail

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def source : Circ :=
  .CCX ShorShiftedCarry.localControl (.add (.lit 2) (.mul (.lit 2) (.var "bits"))) (.lit 1)

def target : QParamPPMAST :=
  ShorModCompare.copyTarget.substEWithAvoid []
    [("base", .lit 2), ("n", .var "bits"), ("flag", .lit 1),
      ("__cw", ShorShiftedCarry.localControl), ("__anc", ShorShiftedCarry.localScratch)]

def scopedCopy (site : GExpr) :=
  (ScopedCalls.inlineAt ShorCompileStages.resolvedGs 132 site [] target).get
    (by qppm_kernel_rfl)

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 23 132
      ⟨site, []⟩ ⟨record, cmap⟩ off source target :=
  (CertifiedBackwardLocal.run site
    (CitedScopeSummary.Summary.local (out := (scopedCopy site).1)
      (after := ⟨(scopedCopy site).2.1, (scopedCopy site).2.2⟩)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)).forget

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 21 ≤ R)
    (hrec : R + record.eval env [] + 63 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record).packet.conditions env := by
  qppm_prepare_closed [context, source, ShorShiftedCarry.localControl]
  all_goals omega

#verify_clean certificate
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopy
