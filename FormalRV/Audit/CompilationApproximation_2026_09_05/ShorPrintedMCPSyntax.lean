import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPTargetPin
import FormalRV.QParamSpecPPM.AllocatedAssociation
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall

/-! The printed MCP body differs from the certified blocks only by shallow association. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPTarget
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def targetGadget : PPMGadget :=
  (ShorPrintedReadout.printedGs.find? (fun g => g.name == "!ctl!modMulMCP")).get
    (by qppm_kernel_rfl)

def body (a : ShorActualInPlace.Actuals) : QParamPPMAST :=
  .app (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM)
    (.app (ShorPrintedMCPCopy.target true)
      (.app (.embed (.var "bits")
        (.call "!ctl!modMulInPlace" (ShorActualInPlace.args a) MapExpr.idM))
        (.app (ShorPrintedMCPCopy.target false)
          (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM))))

theorem pin (a : ShorActualInPlace.Actuals) (site : GExpr) :
    ScopedCallBoundary.targetBody targetGadget (ShorMCPTarget.callArgs a) site =
      (AllocatedAssociation.normalize (body a)).out := by
  qppm_kernel_rfl

#verify_clean pin
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPTarget
