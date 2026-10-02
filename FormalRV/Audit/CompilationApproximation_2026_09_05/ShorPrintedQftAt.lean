import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForwardBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntrySyntax
import FormalRV.QParamSpecPPM.CertifiedCompositionBounds

/-! The retained printed QFT call at a caller allocation entry, with its full error bound. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

theorem reversal_fresh (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    "i" ∉ (ShorQftEntryForward.certificate dim D R M s a off hi hs).packet.after.next.freeVars
      [] := by
  rw [(ShorQftEntryForward.exits dim D R M s a off hi hs).1]
  exact ShorQftEntryForward.exit_fresh s.next hi

noncomputable def body (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :=
  CertifiedPacket.seq (ShorQftEntryForward.certificate dim D R M s a off hi hs)
    (ShorQftEntryReversal.certificate dim D R M
      (ShorQftEntryForward.certificate dim D R M s a off hi hs).packet.after
      (ShorQftEntryForward.certificate dim D R M s a off hi hs).packet.records off
      (reversal_fresh dim D R M s a off hi hs))

noncomputable def called (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 33 129 s a off
      ShorStatements.qftInvStmt ShorPrintedActualQft.target :=
  CertifiedPacket.callWithEntryBodies (g := ShorQftClosure.gadget)
    (pg := ShorQftEntryParts.gadget) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (by qppm_kernel_rfl) (body dim D R M ⟨s.next, []⟩ a off hi hs) rfl rfl
    ShorQftEntryParts.source_pin
    (ShorQftEntryParts.target_shape.symm.trans (ShorQftEntryParts.target_pin s.next hi hs).symm)

theorem full_bounds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (called dim D R M s a off hi hs).packet.bounds env =
      ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds, body, CertifiedPacket.seq_bounds,
    ShorQftEntryReversal.unit_bounds, ShorQftEntryForward.full_bounds]
  simp [Bounds.seq, Bounds.exact]

#verify_clean reversal_fresh
#verify_clean body
#verify_clean called
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
