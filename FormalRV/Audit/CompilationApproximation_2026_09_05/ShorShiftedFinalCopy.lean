import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularFinal

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def mask : GExpr :=
  .add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.var "w")

def source : Circ := .CCX ShorShiftedCarry.localControl mask (.lit 1)

def target : QParamPPMAST :=
  ShorModular.copyTarget.substEWithAvoid []
    [("ctrl", mask), ("flag", .lit 1),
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
    (hw : (GExpr.var "w").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 21 ≤ R)
    (hrec : R + record.eval env [] + 63 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record).packet.conditions env := by
  qppm_prepare_closed [context, source, mask, ShorShiftedCarry.localControl]
  all_goals omega

#verify_clean certificate
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy
