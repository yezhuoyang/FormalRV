import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailBuild

/-! Scalar physical admission for the actual printed inverse-QFT/readout suffix. The
boundary is the QFT's computed record cursor, with no fresh-state reset between calls. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] generated ShorPrintedActualQft.generated
  ShorPrintedReadoutAt.called

theorem conditions (dim D R M : Nat) (env : VarEnv)
    (hsep : (GExpr.var "m").eval env [] ≤ (GExpr.var "rec").eval env [])
    (hdata : (GExpr.var "rec").eval env [] + 2 * (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim) :
    (generated dim D R M).draft.conditions env := by
  unfold generated
  change (ShorPrintedActualQft.generated dim D R M).draft.conditions env ∧
    (suffix dim D R M).packet.conditions env ∧
    (ShorPrintedActualQft.generated dim D R M).draft.hi env =
      (suffix dim D R M).packet.lo env
  refine ⟨ShorPrintedActualQft.conditions dim D R M env (by omega) hanc hrec hfit, ?_, ?_⟩
  · change (ShorPrintedReadoutAt.called dim D R M
      (ShorPrintedActualQft.generated dim D R M).draft.records.cmap (.lit 0)
      (ShorPrintedActualQft.generated dim D R M).draft.after.next
      (ShorPrintedActualQft.generated dim D R M).draft.records.base
      (ShorPrintedActualQft.site_fresh dim D R M)).packet.conditions env
    apply ShorPrintedReadoutAt.physical_admission _ _ _ _ _ _ _ _ env
      (by decide) (ShorPrintedActualQft.site_fresh dim D R M)
      (ShorPrintedActualQft.record_fresh dim D R M)
    · simpa only [nexpr_eval, Nat.zero_add] using hsep
    · exact hdata
    · omega
    · rw [ShorPrintedActualQft.record_value]
      omega
    · exact hfit
  · rw [(ShorPrintedActualQft.intervals dim D R M env).2]
    exact (ShorPrintedReadoutAt.intervals dim D R M
      (ShorPrintedActualQft.generated dim D R M).draft.records.cmap (.lit 0)
      (ShorPrintedActualQft.generated dim D R M).draft.after.next
      (ShorPrintedActualQft.generated dim D R M).draft.records.base
      (ShorPrintedActualQft.site_fresh dim D R M) env).1.symm

#verify_clean conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
