import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQftOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAdmission

/-! Compose the actual inverse-QFT and readout statements against printed saved syntax.
The readout starts at the QFT's real allocator exit. This certifies the two-statement suffix
from a fresh entry; the preceding Hadamard and multiplication statements remain separate. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext printedRawGs printed_library)
attribute [local irreducible] ShorPrintedActualQft.generated ShorPrintedReadoutAt.called

def source : Circ := .seq ShorStatements.qftInvStmt ShorStatements.measurePhaseStmt

def target : QParamPPMAST := .app ShorPrintedActualQft.target ShorPrintedReadoutAt.target

noncomputable def suffix (dim D R M : Nat) :=
  ShorPrintedReadoutAt.afterPrefix dim D R M (ShorPrintedActualQft.generated dim D R M).certificate
    (ShorPrintedActualQft.site_fresh dim D R M) (ShorPrintedActualQft.exit_names dim D R M)
    (by decide) (by change 128 ≤ 128; decide)

noncomputable def generated (dim D R M : Nat) :
    CertifiedSavedFrontend.Generated { printedContext dim D R M with tf := 129 }
      34 source printedRawGs target where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  artifact := by qppm_kernel_rfl
  library := printed_library
  resolved := .app (ShorPrintedActualQft.generated dim D R M).resolved ShorPrintedReadoutAt.target
  resolution := by
    have h : ShorPrintedActualQft.target = (ShorPrintedActualQft.generated dim D R M).resolved :=
      Option.some.inj (ShorPrintedActualQft.generated dim D R M).resolution
    change some (QParamPPMAST.app ShorPrintedActualQft.target ShorPrintedReadoutAt.target) = _
    exact congrArg (fun p ↦ some (QParamPPMAST.app p ShorPrintedReadoutAt.target)) h
  certificate := CertifiedContext.withDefaultFuel
    (CertifiedPacket.seq (ShorPrintedActualQft.generated dim D R M).certificate
      (suffix dim D R M)) 129

attribute [local irreducible] generated

theorem full_bounds (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.bounds env =
      ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  unfold generated
  change (CertifiedPacket.seq (ShorPrintedActualQft.generated dim D R M).certificate
    (suffix dim D R M)).packet.bounds env = _
  rw [suffix, ShorPrintedReadoutAt.preserves_prefix_bounds]
  exact ShorPrintedActualQft.full_bounds dim D R M env

#verify_clean suffix
#verify_clean generated
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
