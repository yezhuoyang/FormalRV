import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedForwardIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedDownIntervals
import FormalRV.QParamSpecPPM.CertifiedCallIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryContracts

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCalledIntervals
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

theorem majority (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (ShorShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.lo env =
        R + record.eval env [] ∧
      (ShorShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  have h := ShorShiftedForwardCarry.loop_intervals .maj dim D R M cmap off site record hs env
  constructor
  · unfold ShorShiftedMajorityClosed.called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold ShorShiftedMajorityClosed.called
    rw [CertifiedPacket.call_upper]
    simpa only [ShorShiftedForwardCarry.record_step_eval] using h.2

theorem descending (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (ShorShiftedDescendingClosed.called kind dim D R M cmap off site record hs).packet.lo env =
        R + record.eval env [] ∧
      (ShorShiftedDescendingClosed.called kind dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  have h := ShorShiftedCarry.loop_intervals (ShorShiftedDescendingClosed.leafKind kind)
    dim D R M cmap off site record hs env
  constructor
  · unfold ShorShiftedDescendingClosed.called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold ShorShiftedDescendingClosed.called
    rw [CertifiedPacket.call_upper]
    simpa only [ShorShiftedCarry.record_step_eval] using h.2

#verify_clean majority
#verify_clean descending
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCalledIntervals
