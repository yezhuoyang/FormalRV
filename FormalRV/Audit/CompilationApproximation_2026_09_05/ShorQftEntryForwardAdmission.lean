import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadderAdmission
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals

/-! The printed triangular QFT fits after a caller prefix using its actual resource cursors. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)
attribute [local irreducible] ShorQftEntryLadder.body

theorem record_step (env : VarEnv) : recordStep.eval env [] = 9 := by qppm_kernel_rfl

theorem record_inside_fresh (a : Cursor) (hs : "s" ∉ a.base.freeVars []) :
    "s" ∉ (insideRecord a.base).freeVars [] := by
  have h : "s" ∉ recordStep.freeVars [] := by
    apply of_decide_eq_true
    qppm_kernel_rfl
  simp [insideRecord, FormalRV.Symbolic.NExpr.freeVars, hs, h]

theorem admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (hoi : "i" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hri : "i" ∉ a.base.freeVars []) (hrs : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 3 * (GExpr.var "m").eval env [] ≤ R)
    (hrec : R + a.base.eval env [] + 9 * (GExpr.var "m").eval env [] ≤ M)
    (hfit : M < dim) :
    (certificate dim D R M s a off hi hs).packet.conditions env := by
  let c := ShorQftEntryLadder.body dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs)
  have hc : child dim D R M off ⟨insideSite s.next, []⟩
      ⟨insideRecord a.base, a.cmap⟩ = some c := by
    unfold child
    rw [dif_pos (inside_fresh s.next hs)]
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m") c.width).isSome =
      true := by rw [ShorQftEntryLadder.width_same]; exact bounded
  have h := CertifiedPacket.deriveLoop_conditions (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) (.var "m") count
    (child dim D R M off) (.lit 3) footprint (hygiene s.next hi) c hc
    (ShorQftEntryLadder.width_same ..) hb (certificate dim D R M s a off hi hs)
    (Option.some_get _).symm env
  rw [h]
  clear h hc hb
  change D ≤ R + a.base.eval env [] ∧
    R + a.base.eval env [] + recordStep.eval env [] * ((GExpr.var "m").eval env [] - 0) ≤ M ∧
    M < dim ∧ _
  rw [record_step]
  refine ⟨by omega, by simpa using hrec, hfit, ?_⟩
  intro j hj
  change j < (GExpr.var "m").eval env [] - 0 at hj
  let inner : VarEnv := ("i", j) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "i" j env [] hoi
  have hrecord : a.base.eval inner [] = a.base.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree a.base "i" j env [] hri
  have hsite : s.next.eval inner [] = s.next.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree s.next "i" j env [] hi
  have hir : (insideRecord a.base).eval inner [] = a.base.eval env [] + j * 9 := by
    simp only [insideRecord, nexpr_eval, record_step, Nat.sub_zero]
    change a.base.eval inner [] + j * 9 = _
    rw [hrecord]
  have his : (insideSite s.next).eval inner [] = s.next.eval env [] + j * 3 := by
    simp only [insideSite, addIndex_eval, mulIndex_eval, loopOrdinal, nexpr_eval, Nat.sub_zero]
    change s.next.eval inner [] + j * 3 = _
    rw [hsite]
  simp only [nexpr_eval, Nat.zero_add]
  change off.eval inner [] = off.eval env [] ∧
    c.packet.lo inner = R + a.base.eval env [] + 9 * j ∧
    c.packet.hi inner = R + a.base.eval env [] + 9 * (j + 1) ∧ c.packet.conditions inner
  have hints := ShorQftEntryLadder.intervals dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs) inner
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [show c.packet.lo inner = R + (insideRecord a.base).eval inner [] from hints.1, hir]
    omega
  · rw [show c.packet.hi inner = R + (insideRecord a.base).eval inner [] + 9 from hints.2, hir]
    omega
  · apply ShorQftEntryLadder.admission dim D R M _ _ off _ inner hos
      (record_inside_fresh a hrs)
    · change off.eval inner [] + j < D
      rw [hoff]
      omega
    · change D + (insideSite s.next).eval inner [] + 3 ≤ R
      rw [his]
      omega
    · change R + (insideRecord a.base).eval inner [] + 9 ≤ M
      rw [hir]
      omega
    · exact hfit

#verify_clean record_step
#verify_clean record_inside_fresh
#verify_clean admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
