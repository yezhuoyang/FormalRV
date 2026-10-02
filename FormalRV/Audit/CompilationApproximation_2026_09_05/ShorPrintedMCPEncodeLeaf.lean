import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeLeafAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeLeafOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.QParamSpecPPM.CertifiedNormalizedRun

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeaf
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorPrintedReadout (printedContext printedGs)
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)

abbrev args := ShorMCPEncodeLeaf.args
abbrev gadget := ShorMCPEncodeLeaf.gadget

def targetGadget : PPMGadget :=
  (printedGs.find? (fun g ↦ g.name == "!ctl!qubitSwap")).get
    (by qppm_kernel_rfl)
def source : Circ := ScopedCallBoundary.sourceBody gadget args
def target (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody targetGadget args site

def scopedBody (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt printedGs 1024 site [] (target site)).get (by qppm_kernel_rfl)

def scope (site : GExpr) :
    CitedScopeSummary.Summary printedGs 1024 ⟨site, []⟩ (target site) where
  out := (scopedBody site).1
  after := ⟨(scopedBody site).2.1, (scopedBody site).2.2⟩
  records := mWidth (scopedBody site).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CertifiedNormalizedRun.certificate (ctx := printedContext dim D R M) (sf := 30)
    (r0 := ⟨record, cmap⟩) (off := off) (src := source) site (scope site)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (printedContext dim D R M) 31 1025
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!qubitSwap" args MapExpr.idM) (.call "!ctl!qubitSwap" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record) rfl rfl rfl rfl

#verify_clean scope
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeaf
