import FormalRV.QParamSpecPPM.CertifiedNormalizedBackward
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamilyDraft
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainCompiler
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainCompiler

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext printedGs)
open ShorControlledCarry (Kind name)

abbrev args := ShorShiftedCarry.args

def targetGadget (kind : Kind) : PPMGadget :=
  (printedGs.find? (fun g ↦ g.name == name kind)).get
    (by cases kind <;> qppm_kernel_rfl)

def source (kind : Kind) : Circ := .call (name kind) args MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) args MapExpr.idM

def body (kind : Kind) : Circ :=
  ScopedCallBoundary.sourceBody (ShorCarryFamily.gadget kind) args

def bodyTarget (kind : Kind) (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody (targetGadget kind) args site

def scopedBody (kind : Kind) (site : GExpr) :=
  (ScopedCalls.inlineAt printedGs 2048 site [] (bodyTarget kind site)).get
    (by cases kind <;> qppm_kernel_rfl)

noncomputable def bodyCertificate (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedBackwardLocal.Certificate (printedContext dim D R M) 15 2048
      ⟨site, []⟩ ⟨record, cmap⟩ off (body kind) (bodyTarget kind site) :=
  CertifiedNormalizedBackward.certificate site
    (CitedScopeSummary.Summary.local (out := (scopedBody kind site).1)
      (after := ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩)
      (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl))
    (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl)

noncomputable def certificate (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedBackwardLocal.Certificate (printedContext dim D R M) 16 2049
      ⟨site, []⟩ ⟨record, cmap⟩ off (source kind) (target kind) :=
  CertifiedBackwardLocal.call (g := ShorCarryFamily.gadget kind)
    (pg := targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (by cases kind <;> qppm_kernel_rfl) (bodyCertificate kind dim D R M cmap off site record)

#verify_clean bodyCertificate
#verify_clean certificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry

