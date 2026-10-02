import FormalRV.QParamSpecPPM.PrimitiveAmplificationBounds
import FormalRV.QParamSpecPPM.GuardedBranchDraft
import FormalRV.QParamSpecPPM.ErrorBudgetComposition

/-! A syntax-directed continuity calculation for existing compiler drafts. Every bound is
derived from the draft's ordinary admission conditions. Sequence adds exponents, a measured
conditional adds one, and a loop multiplies its per-iteration exponent by its trip count. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionContinuity

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation ScopedProductionCore

def Bounded (b : Bounds) (n : Nat) : Prop :=
  0 ≤ b.junkAmp ∧ b.junkAmp ≤ (576 : ℝ)^n

theorem Bounded.mono {b : Bounds} {n m : Nat} (h : Bounded b n) (hn : n ≤ m) :
    Bounded b m := ⟨h.1, h.2.trans (pow_le_pow_right₀ (by norm_num) hn)⟩

theorem exact : Bounded Bounds.exact 0 := by norm_num [Bounded, Bounds.exact]

theorem seq {a b : Bounds} {m n : Nat} (ha : Bounded a m) (hb : Bounded b n) :
    Bounded (a.seq b) (m+n) := by
  refine ⟨mul_nonneg hb.1 ha.1, ?_⟩
  simpa only [Bounds.seq, pow_add, mul_comm] using
    mul_le_mul hb.2 ha.2 ha.1 (pow_nonneg (by norm_num) n)

theorem conditional {b : Bounds} {n : Nat} (h : Bounded b n) :
    0 ≤ b.junkAmp+1 ∧ b.junkAmp+1 ≤ (576 : ℝ)^(n+1) := by
  refine ⟨add_nonneg h.1 zero_le_one, ?_⟩
  have hp : (1 : ℝ) ≤ 576^n := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith [h.2]

theorem fold_nonneg (f : Nat → ℝ) (xs : List Nat) (seed : ℝ) (hs : 0 ≤ seed)
    (h : ∀ k ∈ xs, 0 ≤ f k) :
    0 ≤ ApproximateRegionComposition.ampFoldL f xs seed := by
  induction xs generalizing seed with
  | nil => exact hs
  | cons k ks ih =>
    exact ih _ (mul_nonneg (h k List.mem_cons_self) hs)
      (fun j hj ↦ h j (List.mem_cons_of_mem k hj))

theorem loop (b : Nat → Bounds) (count n : Nat)
    (h : ∀ k < count, Bounded (b k) n) :
    Bounded (Bounds.loop b count) (n*count) := by
  refine ⟨?_, ?_⟩
  · exact fold_nonneg _ _ 1 zero_le_one
      (fun k hk ↦ (h k (List.mem_range.mp hk)).1)
  · simpa only [Bounds.loop, List.length_range, ← pow_mul] using
      ErrorBudgetComposition.ampFoldL_one_le (fun k ↦ (b k).junkAmp) (List.range count)
        (576^n) (by positivity) (fun k hk ↦ h k (List.mem_range.mp hk))

theorem run (ctx : ProductionDraft.Context) (sf : Nat) (st : Cursor) (site : GExpr)
    (src : Circ) (env : VarEnv)
    (h : (ProductionDraft.run ctx sf st (.lit 0) site src).conditions env) :
    Bounded ((ProductionDraft.run ctx sf st (.lit 0) site src).bounds env)
      (ScopedCheckedRun.merged src).length := by
  obtain ⟨hf,hc,hb,hda,har,hrm,hm,hdim⟩ := h
  have hl := ScopedCheckedRunIntervals.layout ctx.cfg st env ctx.ae ctx.dim ctx.D site src
    hc hb hda har (by simpa only [ProductionDraft.Context.cfg,
      ProductionDraft.Context.cfgAt, hm] using hrm)
    (by simpa only [ProductionDraft.Context.cfg, ProductionDraft.Context.cfgAt, hm] using hdim)
  have hlen : (ScopedCheckedRun.items ctx.cfg st site src).length =
      (ScopedCheckedRun.merged src).length := by
    simpa only [List.length_map] using congrArg List.length
      (ScopedRunAllocation.rotations_items ctx.cfg site st (ScopedCheckedRun.merged src))
  refine ⟨PrimitiveRunAmplification.itemsFactor_nonneg _ _ _ _ _, ?_⟩
  simpa only [ProductionDraft.run, runBounds, ScopedCheckedRun.runFactor, hlen] using
    PrimitiveAmplificationBounds.itemsFactor_le_576_pow ctx.cfg env ctx.ae ctx.dim
      (ScopedCheckedRun.items ctx.cfg st site src) hl.ready.resources

#verify_clean Bounded.mono
#verify_clean exact
#verify_clean seq
#verify_clean conditional
#verify_clean fold_nonneg
#verify_clean loop
#verify_clean run

end FormalRV.QParamSpecPPM.ProductionContinuity
