import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.QParamSpecPPM.CertifiedSavedOutcomes

/-! Saved-syntax certificates for the two exact outer Shor callees. The normalized library
is resolved before the body builder runs, so these certify the printed measurement spelling
and sequence association. The multiplication and QFT calls require their own certificates. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees ShorPrintedReadout

noncomputable def hadamards (dim D R M : Nat) :
    CertifiedSavedFrontend.Generated (printedContext dim D R M) 9 hadamardCall
      printedRawGs hadamardTarget :=
  (CertifiedSavedFrontend.build (printedContext dim D R M)
    (CertifiedPrintedFrontend.bodies (printedContext dim D R M)
      (fun _ _ _ _ _ _ _ _ ↦ none) 1) 9 hadamardCall
    printedRawGs hadamardTarget printed_library).get (by qppm_kernel_rfl)

#verify_clean hadamards

noncomputable def readout (dim D R M : Nat) :
    CertifiedSavedFrontend.Generated (printedContext dim D R M) 9 readoutCall
      printedRawGs readoutTarget :=
  (CertifiedSavedFrontend.build (printedContext dim D R M)
    (CertifiedPrintedFrontend.bodies (printedContext dim D R M)
      (fun _ _ _ _ _ _ _ _ ↦ none) 1) 9 readoutCall
    printedRawGs readoutTarget printed_library).get (by qppm_kernel_rfl)

#verify_clean readout

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution
