import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryExact
import FormalRV.QParamSpecPPM.CertifiedCallExact

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

theorem majority_exact (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.isExact =
      true := by
  unfold ShorShiftedMajorityClosed.called
  rw [CertifiedPacket.call_isExact]
  exact ShorShiftedForwardCarry.loop_isExact .maj dim D R M cmap off site record hs

theorem descending_exact (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorShiftedDescendingClosed.called kind dim D R M cmap off site record hs).packet.isExact =
      true := by
  unfold ShorShiftedDescendingClosed.called
  rw [CertifiedPacket.call_isExact]
  exact ShorShiftedCarry.loop_isExact (ShorShiftedDescendingClosed.leafKind kind)
    dim D R M cmap off site record hs

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first dim D R M cmap off site record hs).packet.isExact &&
    (second dim D R M cmap off site record hs).packet.isExact) = true
  apply Bool.and_eq_true_iff.mpr
  exact ⟨majority_exact dim D R M cmap off site record hs,
    descending_exact .unmajority dim D R M cmap off
      (ShorShiftedForwardCarry.exitScope site).next
      (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base
      (next_fresh site hs)⟩

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    ((called dim D R M cmap off site record hs).packet.bounds env).error = 0 :=
  (called dim D R M cmap off site record hs).packet.error_zero
    (isExact dim D R M cmap off site record hs) env

#verify_clean majority_exact
#verify_clean descending_exact
#verify_clean isExact
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
