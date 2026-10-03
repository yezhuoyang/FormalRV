import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata

/-! Exact cursor syntax and binder freshness at the end of the printed QFT reversal. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorPrintedReadout (printedContext)

def exitScope (site : GExpr) : Scope :=
  ⟨addIndex site (mulIndex (.sub hi (.lit 0)) (.lit 9)), []⟩

def exitRecords (a : Cursor) : Cursor :=
  ⟨.add a.base (.mul (.sub hi (.lit 0)) (recordPitch "i" hi count.records)), a.cmap⟩

theorem exits (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) :
    (certificate dim D R M s a off hs).packet.after = exitScope s.next ∧
      (certificate dim D R M s a off hs).packet.records = exitRecords a := by
  have hb : ∀ s a, (FormalRV.QParam.ExprBounds.upperBound "i" hi
      (ShorQftEntrySwap.called dim D R M s a off).width).isSome = true := by
    intro s a
    rw [width_same]
    exact bounded
  exact CertifiedPacket.deriveLoop_metadata (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) hi count
    (child dim D R M off) (.lit 9) footprint (hygiene s.next hs) _ rfl
    (width_same ..) (hb ..) (certificate dim D R M s a off hs) (Option.some_get _).symm

theorem exit_fresh (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    "i" ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars, mulIndex, hi]

theorem record_fresh (a : Cursor) (hr : "i" ∉ a.base.freeVars []) :
    "i" ∉ (exitRecords a).base.freeVars [] := by
  have hp : (recordPitch "i" hi count.records).freeVars [] = [] := by qppm_kernel_rfl
  simp only [exitRecords, FormalRV.Symbolic.NExpr.freeVars, hp]
  simp [hi, FormalRV.Symbolic.NExpr.freeVars, hr]

#verify_clean exits
#verify_clean exit_fresh
#verify_clean record_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
