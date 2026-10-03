import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopCompiler

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext)
attribute [local irreducible] ShorPrintedMCPEncodeLoop.certificateAt

def reverseArgs : List GExpr :=
  [.var "bits", .lit 0, ShorMCPEncodeLeaf.secondBase,
    ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch]

def args : List GExpr :=
  [.var "bits", ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch]

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!encodeAdapter").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorPrintedReadout.printedGs.find? (fun g => g.name == "!ctl!encodeAdapter")).get
    (by qppm_kernel_rfl)

theorem source_pin : ScopedCallBoundary.sourceBody ShorSwapLoop.gadget reverseArgs =
    .forRange "r" (.lit 0) (.var "bits") ShorPrintedMCPEncodeLoop.leaf := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) (hs : "r" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody ShorSwapLoop.parentGadget reverseArgs site =
      .forRange "r" (.lit 0) (.var "bits") ShorPrintedMCPEncodeLoop.targetLeaf := by
  have hp : ShorSwapLoop.parentGadget.params = ["n", "oA", "oB", "__cw", "__anc"] := by
    qppm_kernel_rfl
  have hb : ShorSwapLoop.parentGadget.body = ShorSwapLoop.target := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [hp, hb]
  simp [ShorSwapLoop.target, ShorSwapLoop.targetBody, ShorSwapLoop.args,
    QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, reverseArgs,
    ShorPrintedMCPEncodeLoop.targetLeaf, ShorMCPEncodeLeaf.args, ShorMCPEncodeLeaf.secondBase,
    ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch,
    FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, MapExpr.idM, MapExpr.freeVars, MapExpr.subst, hs]

noncomputable def reverseCalled (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 33 1027
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!revRegSwap" reverseArgs MapExpr.idM)
      (.call "!ctl!revRegSwap" reverseArgs MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := ShorSwapLoop.gadget) (pg := ShorSwapLoop.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorPrintedMCPEncodeLoop.certificateAt dim D R M cmap off site record hs)
    rfl rfl source_pin.symm (target_pin site hs).symm

attribute [local irreducible] reverseCalled
noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 34 1028
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!encodeAdapter" args MapExpr.idM)
      (.call "!ctl!encodeAdapter" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (reverseCalled dim D R M cmap off site record hs)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean source_pin
#verify_clean target_pin
#verify_clean reverseCalled
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
