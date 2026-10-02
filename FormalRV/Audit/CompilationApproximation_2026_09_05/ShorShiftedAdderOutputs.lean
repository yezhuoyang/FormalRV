import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedDownExits

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

def finalScope (site : GExpr) : CitedCallSemantics.Scope :=
  ShorShiftedCarry.exitScope (ShorShiftedForwardCarry.exitScope site).next

noncomputable def finalRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  ShorShiftedCarry.exitRecords .uma dim D R M cmap off
    (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).packet.after = finalScope site ∧
      (called dim D R M cmap off site record hs).packet.records =
        finalRecords dim D R M cmap off record := by
  have h := ShorShiftedCarry.descending_exits .unmajority dim D R M cmap off
    (ShorShiftedForwardCarry.exitScope site).next
    (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base
    (next_fresh site hs)
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    change (⟨(second dim D R M cmap off site record hs).packet.after.next, []⟩ :
      CitedCallSemantics.Scope) = finalScope site
    unfold second
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    exact h.2

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.lo env = R + record.eval env [] ∧
      (called dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 618 * (GExpr.var "bits").eval env [] := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorShiftedCalledIntervals.majority dim D R M cmap off site record hs env).1
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (second dim D R M cmap off site record hs).packet.hi env = _
    unfold second
    rw [(ShorShiftedCalledIntervals.descending .unmajority dim D R M cmap off
      (ShorShiftedForwardCarry.exitScope site).next
      (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base
      (next_fresh site hs) env).2, record_eval]
    omega

#verify_clean exits
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
