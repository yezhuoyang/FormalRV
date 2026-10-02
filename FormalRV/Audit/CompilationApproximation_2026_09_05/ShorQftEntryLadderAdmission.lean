import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLeafFacts

/-! A QFT row's physical conditions follow from separation and freshness of caller cursors. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

theorem ladder_values (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (ladder dim D R M s a off hs).packet.after.next.eval env [] = s.next.eval env [] ∧
      (ladder dim D R M s a off hs).packet.records.base.eval env [] = a.base.eval env [] := by
  obtain ⟨hsite, hrecord⟩ := CertifiedControlledDropLoop.exits
    (printedContext dim D R M) 26 121 s a off "s" (.lit 0) (.var "i")
    (.add (.lit 0) (.var "s")) (.add (.lit 0) (.var "i")) (.sub (.var "i") (.var "s"))
    (hygiene s.next hs)
  change _ = _ ∧ _ = _
  unfold ladder
  rw [hsite, hrecord]
  simp [addIndex_eval, mulIndex_eval, nexpr_eval]

theorem ladder_admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (ho : "s" ∉ off.freeVars []) (hr : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "i").eval env [] < D)
    (hanc : D ≤ R + a.base.eval env []) (hrec : R + a.base.eval env [] ≤ M)
    (hfit : M < dim) :
    (ladder dim D R M s a off hs).packet.conditions env := by
  rw [ladder, CertifiedControlledDropLoop.conditions_iff]
  refine ⟨hanc, hrec, hfit, ?_⟩
  intro j hj
  let inner : VarEnv := ("s", j) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "s" j env [] ho
  have hrecord : a.base.eval inner [] = a.base.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree a.base "s" j env [] hr
  change j < (GExpr.var "i").eval env [] - 0 at hj
  simp only [nexpr_eval, Nat.zero_add]
  change off.eval inner [] = off.eval env [] ∧
    R + a.base.eval inner [] = R + a.base.eval env [] ∧
    off.eval inner [] + j < D ∧
    off.eval inner [] + (GExpr.var "i").eval env [] < D ∧
    j ≠ (GExpr.var "i").eval env [] ∧
    D ≤ R + a.base.eval inner [] ∧ R + a.base.eval inner [] ≤ M ∧ M < dim
  rw [hoff, hrecord]
  omega

theorem admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (ho : "s" ∉ off.freeVars []) (hr : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "i").eval env [] < D)
    (hanc : D + s.next.eval env [] + 3 ≤ R)
    (hrec : R + a.base.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (body dim D R M s a off hs).packet.conditions env := by
  let x := ladder dim D R M s a off hs
  have hv := ladder_values dim D R M s a off hs env
  have hx := CertifiedControlledDropLoop.intervals
    (printedContext dim D R M) 26 121 s a off "s" (.lit 0) (.var "i")
    (.add (.lit 0) (.var "s")) (.add (.lit 0) (.var "i")) (.sub (.var "i") (.var "s"))
    (hygiene s.next hs) env
  change x.packet.conditions env ∧
    (ShorQftEntryParts.hadamard dim D R M x.packet.after x.packet.records off).packet.conditions
      env ∧ x.packet.hi env = _
  refine ⟨ladder_admission dim D R M s a off hs env ho hr hdata (by omega) (by omega)
    hfit, ?_, ?_⟩
  · apply ShorQftEntryParts.h_admission dim D R M x.packet.after x.packet.records off env hdata
    · simpa only [x, hv.1] using hanc
    · simpa only [x, hv.2] using hrec
    · exact hfit
  · rw [(ShorQftEntryParts.h_intervals dim D R M x.packet.after x.packet.records off env).1]
    change (ladder dim D R M s a off hs).packet.hi env = _
    rw [show (ladder dim D R M s a off hs).packet.hi env = R + a.base.eval env [] from hx.2]
    rw [show x.packet.records.base.eval env [] = a.base.eval env [] from hv.2]

theorem intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (body dim D R M s a off hs).packet.lo env = R + a.base.eval env [] ∧
      (body dim D R M s a off hs).packet.hi env = R + a.base.eval env [] + 9 := by
  have hx := CertifiedControlledDropLoop.intervals
    (printedContext dim D R M) 26 121 s a off "s" (.lit 0) (.var "i")
    (.add (.lit 0) (.var "s")) (.add (.lit 0) (.var "i")) (.sub (.var "i") (.var "s"))
    (hygiene s.next hs) env
  constructor
  · exact hx.1
  · change (ShorQftEntryParts.hadamard dim D R M
      (ladder dim D R M s a off hs).packet.after
      (ladder dim D R M s a off hs).packet.records off).packet.hi env = _
    rw [(ShorQftEntryParts.h_intervals dim D R M
      (ladder dim D R M s a off hs).packet.after
      (ladder dim D R M s a off hs).packet.records off env).2,
      (ladder_values dim D R M s a off hs env).2]

#verify_clean ladder_values
#verify_clean ladder_admission
#verify_clean admission
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
