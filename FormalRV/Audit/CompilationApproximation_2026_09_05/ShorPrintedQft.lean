import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftConditions

/-! The inverse QFT is checked against the printed library with retained swap calls. Its
truncated rotations keep their error; every exact coherent leaf uses unit amplification. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open ShorLocalCallees (context parameters)
open ShorPrintedReadout (printedContext printedRawGs printed_library)
open ScopedProductionCore (Bounds)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] generated

theorem compiler_with_budget (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n + 9 * (n / 2) ≤ R)
    (hrec : R + 9 * n + 27 * (n / 2) ≤ M) (hfit : M < dim)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl 33 [] dim
        (parameters n base) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate printedRawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base) target = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((generated dim D R M).draft.lo (parameters n base))
            ((generated dim D R M).draft.hi (parameters n base))) actual S J
          (SExpr.evalF de fuel (ShorQftError.budgetContext ctx n)
            ShorClauseTransfer.synthesisBudget).re := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (generated dim D R M).correct
    (parameters n base) (conditions dim D R M n base hdata hanc hrec hfit)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  intro ρ hρ
  exact (hj ρ hρ).trans (mul_le_mul_of_nonneg_right
    (fits_budget dim D R M n base de fuel ctx) (norm_nonneg ρ))

#verify_clean compiler_with_budget

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft
