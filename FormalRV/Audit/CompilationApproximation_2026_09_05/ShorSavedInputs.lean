import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlBudget
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedInputs
open FormalRV.Framework FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.CorpusShor (shDefs shShorReq)
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.BasisRail (valN_add valN_mul valN_lit)
open ShorControlBudget (ctx grounding)

/-- Adding the spec's r binder commutes with supplying m and the synthesis-error array. -/
theorem budget_reading (Fs dim m bits N a ainv rec : Nat) (z : ℂ) :
    SExpr.evalF shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
      ShorClauseTransfer.synthesisBudget =
    SExpr.evalF shDefs Fs (ShorQftError.budgetContext
      ((ShorSourceRow.ctx Fs dim m bits N a ainv rec).withVar "r" z) m)
      ShorClauseTransfer.synthesisBudget := by
  apply evalF_ctx_congr
  · funext name
    by_cases hr : name = "r"
    · subst name
      simp [ctx, ShorQftError.budgetContext, TruncationBudget.supply,
        Ctx.lookupVar, Ctx.withVar]
    · by_cases hm : name = "m"
      · subst name
        simp [ctx, ShorQftError.budgetContext, TruncationBudget.supply,
        Ctx.lookupVar, Ctx.withVar]
      · simp [ctx, ShorQftError.budgetContext, TruncationBudget.supply,
          Ctx.lookupVar, Ctx.withVar, hr, hm, Ne.symm hr, Ne.symm hm]
  all_goals rfl

theorem budget_wellFormed (Fs dim m bits N a ainv rec : Nat) (z : ℂ) :
    ErrorDefinitions.wellFormed shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
      { ket := .w shEnsW, err := some ShorClauseTransfer.synthesisBudget } := by
  apply ErrorDefinitions.wellFormed_of_old
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp [ApproximateSpec.errorArraysBound, ApproximateSpec.errorArrayNames,
      ShorClauseTransfer.synthesisBudget, ShorClauseTransfer.rotationError,
      ctx, Ctx.withVar, TruncationBudget.supply]
  · rfl
  · change (SExpr.evalF shDefs Fs _ ShorClauseTransfer.synthesisBudget).im = 0
    rw [budget_reading]
    exact ShorQftError.budget_real shDefs Fs _ m
  · change 0 ≤ (SExpr.evalF shDefs Fs _ ShorClauseTransfer.synthesisBudget).re
    rw [budget_reading]
    exact ShorQftError.budget_nonnegative shDefs Fs _ m

theorem range_upper (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi : SExpr)
    (bound w : Nat) (hb : SExpr.evalF de fuel c hi = (bound : ℂ))
    (hw : w ∈ (Band.range Space.q lo hi).wires de fuel c) : w < bound := by
  simp only [Band.wires, beq_iff_eq, reduceCtorEq, if_false, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hlt, eq⟩ := hw
  rw [hb] at hlt
  simp only [toN, toI_natCast, Int.toNat_natCast] at hlt eq
  omega

theorem post_wires (Fs dim m bits N a ainv rec D : Nat) (z : ℂ)
    (hrec : m + 4 * bits + 3 ≤ rec) (hdata : rec + m ≤ D) :
    PostconditionLocality.postWiresBelow shDefs Fs
      ((ctx Fs dim m bits N a ainv rec).withVar "r" z) D { ket := .w shEnsW } := by
  have G := grounding Fs dim m bits N a ainv rec
  have hwork := valN_add shDefs Fs _ _ _ (m + 4 * bits) 3
    (valN_add shDefs Fs _ _ _ m (4 * bits) (G.gm z)
      (valN_mul shDefs Fs _ _ _ 4 bits (valN_lit _ _ _ _) (G.gbits z)))
    (valN_lit _ _ _ _)
  have hend := valN_add shDefs Fs _ _ _ rec m (G.grec z) (G.gm z)
  change ∀ w ∈ Writer.wires shDefs Fs _ shEnsW, w < D
  intro w hw
  simp only [shEnsW, Writer.wires, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · have h := range_upper shDefs Fs _ _ _ m w (G.gm z) hw
    omega
  · have h := range_upper shDefs Fs _ _ _ (m + 4 * bits + 3) w hwork hw
    omega
  · have h := range_upper shDefs Fs _ _ _ (rec + m) w hend hw
    omega


theorem clean_pool (Fs dim m bits N a ainv rec D M lo hi : Nat) (z : ℂ)
    (hdata : m + bits ≤ D) (hstart : D ≤ lo) (horder : lo ≤ hi)
    (hend : hi ≤ M) (hfit : M < dim) :
    Junk.CleanOn dim (RegionComposition.pool M lo hi)
      (ApproximateSpec.inputDensity shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
        dim { ket := .w shAssW }) := by
  have G := grounding Fs dim m bits N a ainv rec
  apply ShorClauseTransfer.idle_wires_clean Fs dim _ _
  · exact RegionComposition.pool_bounds dim M lo hi hend hfit
  · intro w hw
    have low := valN_add shDefs Fs _ _ _ m bits (G.gm z) (G.gbits z)
    change toN (SExpr.evalF shDefs Fs _ (.add (.var "m") (.var "bits"))) ≤ w
    rw [low]
    simp only [toN, toI_natCast, Int.toNat_natCast]
    rw [RegionComposition.mem_pool] at hw
    omega
  · intro w hw
    change w < toN (SExpr.evalF shDefs Fs _ (.var "dim"))
    rw [G.gdim z]
    simpa only [toN, toI_natCast, Int.toNat_natCast] using
      RegionComposition.pool_bounds dim M lo hi hend hfit w hw

/-- Saved quantum-transport side conditions from numeric pool bounds and the actual QFT error. -/
theorem inputs (Fs dim m bits N a ainv rec D M lo hi : Nat) (ε : ℝ)
    (hrec : m + 4 * bits + 3 ≤ rec) (hdata : rec + m ≤ D)
    (hstart : D ≤ lo) (horder : lo ≤ hi) (hend : hi ≤ M) (hfit : M < dim)
    (hbudget : ε ≤ ShorQftError.phaseError m) :
    ScopedExactSpecTransport.Inputs shDefs Fs (ctx Fs dim m bits N a ainv rec) dim
      ShorClauseTransfer.source (some ShorClauseTransfer.synthesisBudget) D
      (RegionComposition.pool M lo hi) ε := by
  change ScopedExactSpecTransport.Inputs shDefs Fs _ dim shShorReq _ D _ ε
  unfold ScopedExactSpecTransport.Inputs
  rw [sh_binders]
  simp only [underBinders, sh_assumes, sh_ensures]
  intro j _
  refine ⟨True.intro, budget_wellFormed Fs dim m bits N a ainv rec _,
    clean_pool Fs dim m bits N a ainv rec D M lo hi _ (by omega)
      hstart horder hend hfit, ?_, post_wires Fs dim m bits N a ainv rec D _ hrec hdata⟩
  change ε ≤ (SExpr.evalF shDefs Fs _ ShorClauseTransfer.synthesisBudget).re
  rw [budget_reading]
  exact hbudget.trans (ShorQftError.phase_fits_budget shDefs Fs _ m)

#verify_clean clean_pool
#verify_clean inputs
#verify_clean budget_reading
#verify_clean budget_wellFormed
#verify_clean range_upper
#verify_clean post_wires
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedInputs
