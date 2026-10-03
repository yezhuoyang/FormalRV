import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLeafFacts
import FormalRV.QParamSpecPPM.CertifiedLoopConditions
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata

/-! Admission and exits for the printed QFT reversal, including empty-loop resource checks. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)
attribute [local irreducible] ShorQftEntrySwap.called

def recordStep : GExpr := recordPitch "i" hi count.records

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "i" (.lit 0)) (.lit 9))

def insideRecord (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "i") (.lit 0)) recordStep)

theorem record_step (env : VarEnv) : recordStep.eval env [] = 27 := by qppm_kernel_rfl

theorem admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) (env : VarEnv)
    (ho : "i" ∉ off.freeVars []) (hr : "i" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + a.base.eval env [] + 27 * ((GExpr.var "m").eval env [] / 2) ≤ M)
    (hfit : M < dim) :
    (certificate dim D R M s a off hs).packet.conditions env := by
  let c := ShorQftEntrySwap.called dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" hi c.width).isSome = true := by
    rw [width_same]
    exact bounded
  have h := CertifiedPacket.deriveLoop_conditions (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) hi count
    (child dim D R M off) (.lit 9) footprint (hygiene s.next hs) c rfl
    (width_same ..) hb (certificate dim D R M s a off hs) (Option.some_get _).symm env
  rw [h]
  clear h hb
  change D ≤ R + a.base.eval env [] ∧
    R + a.base.eval env [] + recordStep.eval env [] * ((GExpr.var "m").eval env [] / 2 - 0) ≤
      M ∧ M < dim ∧ _
  rw [record_step]
  refine ⟨by omega, by simpa using hrec, hfit, ?_⟩
  intro j hj
  change j < (GExpr.var "m").eval env [] / 2 - 0 at hj
  let inner : VarEnv := ("i", j) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "i" j env [] ho
  have hrecord : a.base.eval inner [] = a.base.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree a.base "i" j env [] hr
  have hsite : s.next.eval inner [] = s.next.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree s.next "i" j env [] hs
  have hir : (insideRecord a.base).eval inner [] = a.base.eval env [] + j * 27 := by
    simp only [insideRecord, nexpr_eval, record_step, Nat.sub_zero]
    change a.base.eval inner [] + j * 27 = _
    rw [hrecord]
  have his : (insideSite s.next).eval inner [] = s.next.eval env [] + j * 9 := by
    simp only [insideSite, addIndex_eval, mulIndex_eval, loopOrdinal, nexpr_eval, Nat.sub_zero]
    change s.next.eval inner [] + j * 9 = _
    rw [hsite]
  simp only [nexpr_eval, Nat.zero_add]
  change off.eval inner [] = off.eval env [] ∧
    c.packet.lo inner = R + a.base.eval env [] + recordStep.eval env [] * j ∧
    c.packet.hi inner = R + a.base.eval env [] + recordStep.eval env [] * (j + 1) ∧
    c.packet.conditions inner
  rw [record_step]
  have hints := ShorQftEntrySwap.intervals dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off inner
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [show c.packet.lo inner = R + (insideRecord a.base).eval inner [] from hints.1, hir]
    omega
  · rw [show c.packet.hi inner = R + (insideRecord a.base).eval inner [] + 27 from hints.2, hir]
    omega
  · apply ShorQftEntrySwap.admission dim D R M _ _ off inner
    · exact hj
    · change off.eval inner [] + (GExpr.var "m").eval env [] ≤ D
      rwa [hoff]
    · change D + (insideSite s.next).eval inner [] + 9 ≤ R
      rw [his]
      omega
    · change R + (insideRecord a.base).eval inner [] + 27 ≤ M
      rw [hir]
      omega
    · exact hfit

theorem intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) (env : VarEnv) :
    (certificate dim D R M s a off hs).packet.lo env = R + a.base.eval env [] ∧
      (certificate dim D R M s a off hs).packet.hi env =
        R + a.base.eval env [] + 27 * ((GExpr.var "m").eval env [] / 2) := by
  let c := ShorQftEntrySwap.called dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" hi c.width).isSome = true := by
    rw [width_same]
    exact bounded
  have h := CertifiedPacket.deriveLoop_intervals (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) hi count
    (child dim D R M off) (.lit 9) footprint (hygiene s.next hs) c rfl
    (width_same ..) hb (certificate dim D R M s a off hs) (Option.some_get _).symm env
  change _ = _ ∧ _ = R + a.base.eval env [] + recordStep.eval env [] * hi.eval env [] at h
  simpa only [record_step, hi, nexpr_eval] using h

#verify_clean record_step
#verify_clean admission
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
