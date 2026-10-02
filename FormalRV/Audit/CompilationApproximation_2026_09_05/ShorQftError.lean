import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftClosure
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftBudget

/-! The full generated inverse-QFT error after proving unit amplification for its exact
allocating runs. This includes the Hadamards and the final swap reversal. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError

open FormalRV.QParamSpecPPM
open ShorQftClosure (generated)
open ShorLocalCallees (parameters)
open ScopedProductionCore (Bounds)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open scoped Matrix.Norms.L2Operator

noncomputable def phaseError (n : Nat) : ℝ :=
  ((List.range n).map (fun i ↦
    ((List.range i).map (fun s ↦ RzTruncationPacket.error (i - s))).sum)).sum

theorem bounds_shape (dim D R M n base : Nat) :
    (generated dim D R M).draft.bounds (parameters n base) =
      Bounds.seq
        (Bounds.loop (fun i ↦ Bounds.seq
          (Bounds.loop (fun s ↦ ⟨RzTruncationPacket.error ((0 + i) - (0 + s)), 1, 1, 1⟩)
            ((0 + i) - 0)) Bounds.exact) (n - 0))
        (Bounds.loop (fun _ ↦ Bounds.exact) ((n / 2) - 0)) := by
  qppm_kernel_rfl

theorem full_error (dim D R M n base : Nat) :
    ((generated dim D R M).draft.bounds (parameters n base)).error = phaseError n := by
  rw [bounds_shape]
  simp [Bounds.loop_unit, Bounds.seq, Bounds.exact, phaseError]

noncomputable def budgetContext (ctx : Ctx) (n : Nat) : Ctx :=
  (TruncationBudget.supply ctx TruncationBudget.values).withVar "m" (n : ℂ)

theorem budget_supplied (ctx : Ctx) (n : Nat) :
    ErrorInputs.Supplied (budgetContext ctx n) ShorClauseTransfer.synthesisBudget := rfl

theorem eval_sum_map (de : DefEnv) (fuel : Nat) (ctx : Ctx) (v : String) (bd bo : SExpr) :
    SExpr.evalF de fuel ctx (.sum v bd bo) =
      ((List.range (toN (SExpr.evalF de fuel ctx bd))).map
        (fun (i : Nat) ↦ SExpr.evalF de fuel (ctx.withVar v (i : ℂ)) bo)).sum := by
  calc
    _ = (List.range (toN (SExpr.evalF de fuel ctx bd))).foldl
        (fun acc (i : Nat) ↦ acc + SExpr.evalF de fuel (ctx.withVar v (i : ℂ)) bo) 0 :=
      evalF_sum_any de fuel ctx v bd bo
    _ = _ := by
      symm
      rw [List.sum_eq_foldl, List.foldl_map]

theorem budget_value (de : DefEnv) (fuel : Nat) (ctx : Ctx) (n : Nat) :
    SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget =
      ((List.range n).map (fun i ↦ ((List.range i).map (fun s ↦
        ((3 * RzTruncationPacket.error (i - s + 1) : ℝ) : ℂ))).sum)).sum := by
  unfold ShorClauseTransfer.synthesisBudget
  rw [eval_sum_map]
  have hm : SExpr.evalF de fuel (budgetContext ctx n) (.var "m") = (n : ℂ) := by
    rw [evalF_var_any]
    rfl
  rw [hm]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [eval_sum_map]
  have hv : SExpr.evalF de fuel ((budgetContext ctx n).withVar "rv_i" (i : ℂ))
      (.var "rv_i") = (i : ℂ) := by
    rw [evalF_var_any]
    rfl
  rw [hv]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [evalF_add_any, evalF_add_any]
  change (SExpr.evalF de fuel
      (ShorTruncationBudget.rungContext (ctx.withVar "m" (n : ℂ)) i s) _ +
    (SExpr.evalF de fuel
      (ShorTruncationBudget.rungContext (ctx.withVar "m" (n : ℂ)) i s) _ +
    SExpr.evalF de fuel
      (ShorTruncationBudget.rungContext (ctx.withVar "m" (n : ℂ)) i s) _)) = _
  simp only [ShorTruncationBudget.rung_value de fuel _ i s (List.mem_range.mp hs).le]
  push_cast
  ring

theorem real_sum (xs : List ℂ) : xs.sum.re = (xs.map Complex.re).sum :=
  map_list_sum Complex.reAddGroupHom xs

theorem budget_real (de : DefEnv) (fuel : Nat) (ctx : Ctx) (n : Nat) :
    (SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget).im = 0 := by
  rw [budget_value]
  have hi (xs : List ℂ) : xs.sum.im = (xs.map Complex.im).sum :=
    map_list_sum Complex.imAddGroupHom xs
  simp [hi, List.map_map, Function.comp_def]

theorem phase_fits_budget (de : DefEnv) (fuel : Nat) (ctx : Ctx) (n : Nat) :
    phaseError n ≤
      (SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget).re := by
  rw [budget_value]
  simp only [real_sum, List.map_map, Function.comp_def, Complex.ofReal_re]
  unfold phaseError
  apply List.sum_le_sum
  intro i hi
  apply List.sum_le_sum
  intro s hs
  rw [ShorQftBudget.error_successor (i - s)]
  linarith [RzTruncationPacket.error_pos (i - s + 1)]

theorem full_fits_budget (dim D R M n base : Nat) (de : DefEnv) (fuel : Nat) (ctx : Ctx) :
    ((generated dim D R M).draft.bounds (parameters n base)).error ≤
      (SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget).re := by
  rw [full_error]
  exact phase_fits_budget de fuel ctx n

theorem budget_nonnegative (de : DefEnv) (fuel : Nat) (ctx : Ctx) (n : Nat) :
    0 ≤ (SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget).re := by
  apply le_trans (b := phaseError n) ?_ (phase_fits_budget de fuel ctx n)
  unfold phaseError
  apply List.sum_nonneg
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  apply List.sum_nonneg
  intro y hy
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
  exact (RzTruncationPacket.error_pos (i - s)).le

theorem compiler_with_budget (dim D R M n base : Nat) (de : DefEnv) (fuel : Nat) (ctx : Ctx)
    (hdata : base + n ≤ D) (hanc : D + 3 * n + 9 * (n / 2) ≤ R)
    (hrec : R + 9 * n + 27 * (n / 2) ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 32 [] dim (parameters n base) 0
        ShorQftClosure.gadget.body S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base)
        (generated dim D R M).stage.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((generated dim D R M).draft.lo (parameters n base))
            ((generated dim D R M).draft.hi (parameters n base))) actual S J
          (SExpr.evalF de fuel (budgetContext ctx n) ShorClauseTransfer.synthesisBudget).re := by
  obtain ⟨S, actual, hs, ht, J, hJ⟩ :=
    @ShorQftClosure.compiler_correct dim D R M n base hdata hanc hrec hfit
  refine ⟨S, actual, hs, ht, J, ?_⟩
  intro ρ hρ
  exact (hJ ρ hρ).trans
    (mul_le_mul_of_nonneg_right (full_fits_budget dim D R M n base de fuel ctx) (norm_nonneg ρ))

#verify_clean bounds_shape
#verify_clean full_error
#verify_clean budget_value
#verify_clean budget_supplied
#verify_clean budget_real
#verify_clean budget_nonnegative
#verify_clean full_fits_budget
#verify_clean compiler_with_budget

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftError
