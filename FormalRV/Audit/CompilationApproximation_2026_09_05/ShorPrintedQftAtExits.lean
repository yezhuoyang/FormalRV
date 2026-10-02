import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForwardScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversalExits

/-! The QFT call exports exactly its allocator exits; callee-local names do not escape. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation

theorem exits (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    (called dim D R M s a off hi hs).packet.after =
        ShorQftEntryReversal.exitScope (ShorQftEntryForward.exitScope s.next).next ∧
      (called dim D R M s a off hi hs).packet.records =
        ShorQftEntryReversal.exitRecords (ShorQftEntryForward.exitRecords a) := by
  let entry : Scope := ⟨s.next, []⟩
  let x := ShorQftEntryForward.certificate dim D R M entry a off hi hs
  let hy := reversal_fresh dim D R M entry a off hi hs
  let y := ShorQftEntryReversal.certificate dim D R M x.packet.after x.packet.records off hy
  have hx := ShorQftEntryForward.exits dim D R M entry a off hi hs
  have he := ShorQftEntryReversal.exits dim D R M x.packet.after x.packet.records off hy
  constructor
  · change (⟨y.packet.after.next, []⟩ : Scope) = _
    rw [show y.packet.after = _ from he.1, show x.packet.after = _ from hx.1]
    rfl
  · change y.packet.records = _
    rw [show y.packet.records = _ from he.2, show x.packet.records = _ from hx.2]

theorem names_empty (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    (called dim D R M s a off hi hs).packet.after.names = [] := rfl

theorem site_fresh (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    "i" ∉ (called dim D R M s a off hi hs).packet.after.next.freeVars [] := by
  rw [(exits dim D R M s a off hi hs).1]
  exact ShorQftEntryReversal.exit_fresh _ (ShorQftEntryForward.exit_fresh s.next hi)

theorem record_fresh (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars [])
    (hr : "i" ∉ a.base.freeVars []) :
    "i" ∉ (called dim D R M s a off hi hs).packet.records.base.freeVars [] := by
  rw [(exits dim D R M s a off hi hs).2]
  exact ShorQftEntryReversal.record_fresh _ (ShorQftEntryForward.record_fresh a hr)

#verify_clean exits
#verify_clean names_empty
#verify_clean site_fresh
#verify_clean record_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
