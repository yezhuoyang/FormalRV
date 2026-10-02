import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedDownIntervals
import FormalRV.QParamSpecPPM.CertifiedCallIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedMajorityClosed

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCalledIntervals
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorPrintedShiftedMajorityClosed.called
  ShorPrintedShiftedDescendingClosed.called

theorem majority (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (ShorPrintedShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.lo env =
        R + record.eval env [] ∧
      (ShorPrintedShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  have h := ShorPrintedShiftedForwardCarry.loop_intervals .maj
    dim D R M cmap off site record hs env
  constructor
  · unfold ShorPrintedShiftedMajorityClosed.called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold ShorPrintedShiftedMajorityClosed.called
    rw [CertifiedPacket.call_upper]
    simpa only [ShorPrintedShiftedForwardCarry.record_step_eval] using h.2

theorem descending (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (ShorPrintedShiftedDescendingClosed.called kind
      dim D R M cmap off site record hs).packet.lo env =
        R + record.eval env [] ∧
      (ShorPrintedShiftedDescendingClosed.called kind
        dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  have h := ShorPrintedShiftedCarry.loop_intervals
    (ShorPrintedShiftedDescendingClosed.leafKind kind)
    dim D R M cmap off site record hs env
  constructor
  · unfold ShorPrintedShiftedDescendingClosed.called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold ShorPrintedShiftedDescendingClosed.called
    rw [CertifiedPacket.call_upper]
    simpa only [ShorPrintedShiftedCarry.record_step_eval] using h.2

#verify_clean majority
#verify_clean descending
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCalledIntervals
