import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward

/-! The printed triangular QFT accumulates exactly the established phase-error expression. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

theorem full_bounds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (certificate dim D R M s a off hi hs).packet.bounds env =
      ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  let c := ShorQftEntryLadder.body dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs)
  have hc : child dim D R M off ⟨insideSite s.next, []⟩
      ⟨insideRecord a.base, a.cmap⟩ = some c := by
    unfold child
    rw [dif_pos (inside_fresh s.next hs)]
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m") c.width).isSome =
      true := by rw [ShorQftEntryLadder.width_same]; exact bounded
  have h := CertifiedPacket.deriveLoop_bounds (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) false "i" (.lit 0) (.var "m") count
    (child dim D R M off) (.lit 3) footprint (hygiene s.next hi) c hc
    (ShorQftEntryLadder.width_same ..) hb (certificate dim D R M s a off hi hs)
    (Option.some_get _).symm env
  rw [h]
  simp only [c, ShorQftEntryLadder.bounds]
  simp [printedContext, ShorLocalCallees.context, nexpr_eval,
    Bounds.loop_unit, Bounds.seq, Bounds.exact, ShorQftError.phaseError]

#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
