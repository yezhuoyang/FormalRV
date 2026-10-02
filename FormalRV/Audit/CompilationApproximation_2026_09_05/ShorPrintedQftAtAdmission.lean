import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForwardScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversalAdmission

/-! The retained printed QFT's physical admission after a caller prefix. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation

theorem body_admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (hoi : "i" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hri : "i" ∉ a.base.freeVars []) (hrs : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + a.base.eval env [] + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim) :
    (body dim D R M s a off hi hs).packet.conditions env := by
  let x := ShorQftEntryForward.certificate dim D R M s a off hi hs
  have he := ShorQftEntryForward.exits dim D R M s a off hi hs
  have hv : x.packet.after.next.eval env [] =
      s.next.eval env [] + 3 * (GExpr.var "m").eval env [] := by
    rw [he.1]
    exact ShorQftEntryForward.site_value s.next env
  have hr : x.packet.records.base.eval env [] =
      a.base.eval env [] + 9 * (GExpr.var "m").eval env [] := by
    rw [he.2]
    exact ShorQftEntryForward.record_value a env
  have hrfree : "i" ∉ x.packet.records.base.freeVars [] := by
    rw [he.2]
    exact ShorQftEntryForward.record_fresh a hri
  change x.packet.conditions env ∧
    (ShorQftEntryReversal.certificate dim D R M x.packet.after x.packet.records off
      (reversal_fresh dim D R M s a off hi hs)).packet.conditions env ∧ x.packet.hi env = _
  refine ⟨ShorQftEntryForward.admission dim D R M s a off hi hs env hoi hos hri hrs
    hdata (by omega) (by omega) hfit, ?_, ?_⟩
  · apply ShorQftEntryReversal.admission dim D R M x.packet.after x.packet.records off _ env
      hoi hrfree hdata
    · rw [hv]
      simpa only [Nat.add_assoc] using hanc
    · rw [hr]
      omega
    · exact hfit
  · rw [(ShorQftEntryReversal.intervals dim D R M x.packet.after x.packet.records off
      (reversal_fresh dim D R M s a off hi hs) env).1]
    rw [show x.packet.hi env = R + a.base.eval env [] + 9 * (GExpr.var "m").eval env []
      from (ShorQftEntryForward.intervals dim D R M s a off hi hs env).2, hr]
    omega

theorem physical_admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (hoi : "i" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hri : "i" ∉ a.base.freeVars []) (hrs : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + a.base.eval env [] + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim) :
    (called dim D R M s a off hi hs).packet.conditions env := by
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide,
    body_admission dim D R M ⟨s.next, []⟩ a off hi hs env hoi hos hri hrs hdata hanc hrec hfit⟩

#verify_clean body_admission
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
