import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailConditions

/-! Approximation-aware compiler correctness for Shor's actual two-statement printed suffix.
This is a suffix theorem; the full saved-file Shor obligation still needs the earlier calls. -/

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open ShorPrintedReadout (printedRawGs)
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] generated

theorem compiler_with_budget (dim D R M : Nat) (env : VarEnv)
    (hsep : (GExpr.var "m").eval env [] ≤ (GExpr.var "rec").eval env [])
    (hdata : (GExpr.var "rec").eval env [] + 2 * (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl 34 [] dim
        env 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate printedRawGs 129 [] dim
        (.lit D) (.lit R) (.lit M) env target = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((generated dim D R M).draft.lo env)
            ((generated dim D R M).draft.hi env)) actual S J
          (SExpr.evalF de fuel (ShorQftError.budgetContext ctx ((GExpr.var "m").eval env []))
            ShorClauseTransfer.synthesisBudget).re := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (generated dim D R M).correct env
    (conditions dim D R M env hsep hdata hanc hrec hfit)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  intro ρ hρ
  have hbudget : ((generated dim D R M).draft.bounds env).error ≤
      (SExpr.evalF de fuel (ShorQftError.budgetContext ctx ((GExpr.var "m").eval env []))
        ShorClauseTransfer.synthesisBudget).re := by
    rw [full_bounds]
    exact ShorQftError.phase_fits_budget de fuel ctx _
  exact (hj ρ hρ).trans (mul_le_mul_of_nonneg_right hbudget (norm_nonneg ρ))

#verify_clean compiler_with_budget
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTail
