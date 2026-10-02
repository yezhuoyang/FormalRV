import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedInputs
import FormalRV.QParamSpecPPM.ScopedOutcomeTransport
import FormalRV.QParamSpecPPM.OutcomeBudget

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedOutcomes
open FormalRV.Framework FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor (shDefs shShorReq)
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes
open ShorControlBudget (ctx grounding)
open ApproximateOutcomes
open scoped Matrix.Norms.L2Operator

theorem quantum_budget (Fs dim m bits N a ainv rec : Nat) (z : ℂ) :
    budgetWellFormed shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
      (some ShorClauseTransfer.synthesisBudget) := by
  change ApproximateSpec.errorWellFormed shDefs Fs _
    { ket := default, err := some ShorClauseTransfer.synthesisBudget }
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp [ApproximateSpec.errorArraysBound, ApproximateSpec.errorArrayNames,
      ShorClauseTransfer.synthesisBudget, ShorClauseTransfer.rotationError,
      ctx, Ctx.withVar, TruncationBudget.supply]
  · rfl
  · change (SExpr.evalF shDefs Fs _ ShorClauseTransfer.synthesisBudget).im = 0
    rw [ShorSavedInputs.budget_reading]
    exact ShorQftError.budget_real shDefs Fs _ m
  · change 0 ≤ (SExpr.evalF shDefs Fs _ ShorClauseTransfer.synthesisBudget).re
    rw [ShorSavedInputs.budget_reading]
    exact ShorQftError.budget_nonnegative shDefs Fs _ m

theorem dimension (Fs dim m bits N a ainv rec : Nat) (z : ℂ) :
    ((ctx Fs dim m bits N a ainv rec).withVar "r" z).lookupVar "dim" = (dim : ℂ) := by
  simpa only [evalF_var_any] using (grounding Fs dim m bits N a ainv rec).gdim z

theorem probability_budget (Fs dim m bits N a ainv rec : Nat) (z : ℂ) :
    budgetWellFormed shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
      (some (ProbabilityBudgetExpression.conservative ShorClauseTransfer.synthesisBudget)) := by
  apply ProbabilityBudgetExpression.conservative_wellFormed shDefs Fs _ dim
    (dimension Fs dim m bits N a ainv rec z)
  · simp [ctx, ShorSourceRow.ctx, TruncationBudget.supply, Ctx.withVar, blockCtx]
  · exact quantum_budget Fs dim m bits N a ainv rec z

theorem read_wires (Fs dim m bits N a ainv rec D : Nat) (z : ℂ)
    (hdata : rec + m + m ≤ D) :
    ScopedOutcomeTransport.wiresBelow shDefs Fs
      ((ctx Fs dim m bits N a ainv rec).withVar "r" z) D shShorReq.outcomes := by
  rw [sh_outcomes_pin]
  change ∀ j < eventWidth shDefs Fs _ shPred, _ + j < D
  rw [shPred_width shDefs Fs _ m ((grounding Fs dim m bits N a ainv rec).gm z)]
  have hr : ((ctx Fs dim m bits N a ainv rec).withVar "r" z).recBase = rec + m :=
    shor_blockCtx_recBase shDefs Fs dim m bits N a ainv rec
  rw [hr]
  omega

theorem event_fits (Fs dim m bits N a ainv rec : Nat) (z : ℂ) (hm : m ≤ dim) :
    OutcomeBudget.eventWidthsFit shDefs Fs
      ((ctx Fs dim m bits N a ainv rec).withVar "r" z) dim shShorReq.outcomes := by
  rw [sh_outcomes_pin]
  change eventWidth shDefs Fs _ shPred ≤ dim
  rw [shPred_width shDefs Fs _ m ((grounding Fs dim m bits N a ainv rec).gm z)]
  exact hm

theorem inputs (Fs dim m bits N a ainv rec D M lo hi : Nat) (ε : ℝ)
    (hinput : m + bits ≤ D) (hdata : rec + m + m ≤ D)
    (hstart : D ≤ lo) (horder : lo ≤ hi) (hend : hi ≤ M) (hfit : M < dim)
    (hε : 0 ≤ ε) (hbudget : ε ≤ ShorQftError.phaseError m) :
    ScopedOutcomeTransport.Inputs shDefs Fs (ctx Fs dim m bits N a ainv rec) dim
      ShorClauseTransfer.source
      (some (ProbabilityBudgetExpression.conservative ShorClauseTransfer.synthesisBudget))
      none D (RegionComposition.pool M lo hi) ε := by
  change ScopedOutcomeTransport.Inputs shDefs Fs _ dim shShorReq _ none D _ ε
  unfold ScopedOutcomeTransport.Inputs
  rw [sh_binders]
  simp only [underBinders, sh_assumes, SpecErrorEmission.combine]
  intro j _ _
  refine ⟨probability_budget Fs dim m bits N a ainv rec _,
    ShorSavedInputs.clean_pool Fs dim m bits N a ainv rec D M lo hi _
      hinput hstart horder hend hfit,
    read_wires Fs dim m bits N a ainv rec D _ hdata, ?_⟩
  rw [ProbabilityBudgetExpression.conservative_value shDefs Fs _ dim
    (dimension Fs dim m bits N a ainv rec _)]
  have h := OutcomeBudget.conservative_probability_budget shDefs Fs
    ((ctx Fs dim m bits N a ainv rec).withVar "r" (j : ℂ)) dim
    { ket := .w shAssW } shAssW rfl (by rfl) shShorReq.outcomes
    (event_fits Fs dim m bits N a ainv rec (j : ℂ) (by omega)) ε hε
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  rw [ShorSavedInputs.budget_reading]
  exact hbudget.trans (ShorQftError.phase_fits_budget shDefs Fs _ m)

#verify_clean quantum_budget
#verify_clean dimension
#verify_clean probability_budget
#verify_clean read_wires
#verify_clean event_fits
#verify_clean inputs
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedOutcomes
