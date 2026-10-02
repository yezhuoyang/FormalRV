import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPBeforeCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPAfterCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceArguments
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeCall

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPTarget
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def callArgs (a : ShorActualInPlace.Actuals) : List GExpr :=
  [.var "bits", .var "N", a.a, a.ainv, ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch]

def body (a : ShorActualInPlace.Actuals) : QParamPPMAST :=
  .app (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM)
    (.app (.app ShorMCPBeforeCopy.target
      (.embed (.var "bits") (.call "!ctl!modMulInPlace" (ShorActualInPlace.args a) MapExpr.idM)))
      (.app ShorMCPAfterCopy.target
        (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM)))

theorem pin (a : ShorActualInPlace.Actuals) (site : GExpr) :
    ScopedCallBoundary.targetBody ShorMultiplication.targetMCP (callArgs a) site = body a := by
  qppm_kernel_rfl

#verify_clean pin
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPTarget
