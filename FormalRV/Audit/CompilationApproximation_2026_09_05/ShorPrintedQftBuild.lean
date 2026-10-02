import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError

/-! The inverse QFT is checked against the printed library with retained swap calls. Its
truncated rotations keep their error; every exact coherent leaf uses unit amplification. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open ShorLocalCallees (context parameters)
open ShorPrintedReadout (printedContext printedRawGs printed_library)
open ScopedProductionCore (Bounds)
open scoped Matrix.Norms.L2Operator

def source : Circ := .call "qftInv" [.var "n", .var "base"] MapExpr.idM

def target : QParamPPMAST := .call "qftInv" [.var "n", .var "base"] MapExpr.idM

noncomputable def generated (dim D R M : Nat) :
    CertifiedSavedFrontend.Generated (printedContext dim D R M) 33 source
      printedRawGs target :=
  (CertifiedSavedFrontend.build (printedContext dim D R M)
    (CertifiedPrintedFrontend.bodies (printedContext dim D R M)
      (fun _ _ _ _ _ _ _ _ ↦ none) 3) 33 source printedRawGs target printed_library).get
    (by qppm_kernel_rfl)

#verify_clean generated

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft
