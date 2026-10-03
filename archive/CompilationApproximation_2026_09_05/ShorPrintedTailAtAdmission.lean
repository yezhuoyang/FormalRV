import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAtAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAtScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAdmission

/-! The actual printed QFT/readout suffix at arbitrary caller entries, with full approximation. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

theorem admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (hoi : "i" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hri : "i" ∉ a.base.freeVars []) (hrs : "s" ∉ a.base.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ (GExpr.var "rec").eval env [])
    (hout : (GExpr.var "rec").eval env [] + 2 * (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + a.base.eval env [] + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim) :
    (certificate dim D R M s a off hi hs).packet.conditions env := by
  let x := ShorPrintedQftAt.called dim D R M s a off hi hs
  let hsite := ShorPrintedQftAt.site_fresh dim D R M s a off hi hs
  have hr := ShorPrintedQftAt.record_value dim D R M s a off hi hs env
  have hc := ShorPrintedQftAt.physical_admission dim D R M s a off hi hs env hoi hos hri hrs
    (by omega) hanc hrec hfit
  change x.packet.conditions env ∧ _ ∧ _
  refine ⟨hc, ?_, ?_⟩
  · change (ShorPrintedReadoutAt.called dim D R M x.packet.records.cmap off
      x.packet.after.next x.packet.records.base hsite).packet.conditions env
    apply ShorPrintedReadoutAt.physical_admission dim D R M x.packet.records.cmap off
      x.packet.after.next x.packet.records.base env hoi hsite
      (ShorPrintedQftAt.record_fresh dim D R M s a off hi hs hri) hdata hout
    · omega
    · change R + (ShorPrintedQftAt.called dim D R M s a off hi hs).packet.records.base.eval
        env [] ≤ M
      rw [hr]
      omega
    · exact hfit
  · change x.packet.hi env =
      (ShorPrintedReadoutAt.called dim D R M x.packet.records.cmap off
        x.packet.after.next x.packet.records.base hsite).packet.lo env
    rw [(ShorPrintedReadoutAt.intervals dim D R M x.packet.records.cmap off x.packet.after.next
      x.packet.records.base hsite env).1]
    exact (ShorPrintedQftAt.intervals dim D R M s a off hi hs env).2

#verify_clean admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
