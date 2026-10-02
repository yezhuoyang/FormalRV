import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryAdmission
import FormalRV.QParamSpecPPM.CertifiedPacketRun

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeLeaf
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)

def control : GExpr := .add (.mul (.lit 4) (.var "bits")) (.lit 5)
def scratch : GExpr := .add (.mul (.lit 4) (.var "bits")) (.lit 6)
def secondBase : GExpr :=
  .add (.var "bits")
    (.add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.lit 0))

def args : List GExpr :=
  [.add (.lit 0) (.var "r"),
    .add secondBase (.sub (.sub (.var "bits") (.lit 1)) (.var "r")), control, scratch]

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!qubitSwap").get (by qppm_kernel_rfl)
def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!qubitSwap")).get
    (by qppm_kernel_rfl)
def source : Circ := ScopedCallBoundary.sourceBody gadget args
def target (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody targetGadget args site

def scopedBody (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 141 site [] (target site)).get (by qppm_kernel_rfl)

def scope (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 141 ⟨site, []⟩ (target site) where
  out := (scopedBody site).1
  after := ⟨(scopedBody site).2.1, (scopedBody site).2.2⟩
  records := mWidth (scopedBody site).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CertifiedPacket.run (ctx := context dim D R M) (sf := 30)
    (r0 := ⟨record, cmap⟩) (off := off) (src := source) site (scope site)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 31 142
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!qubitSwap" args MapExpr.idM) (.call "!ctl!qubitSwap" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record) rfl rfl rfl rfl

#verify_clean scope
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeLeaf
