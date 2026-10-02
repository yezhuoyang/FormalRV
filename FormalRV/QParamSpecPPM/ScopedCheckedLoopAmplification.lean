import FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
import FormalRV.QParamSpecPPM.PrimitiveAmplificationBounds
import FormalRV.QParamSpecPPM.ErrorBudgetComposition

/-! A scalar inherited-error ceiling for the actual descending-loop resource map. The
checked per-iteration layout provides every finite norm bound. Source-comparison reset is
kept as a separate factor; no reset is added to the target execution.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedLoopAmplification

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged items runFactor)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_bounds)

theorem iteration_le (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim off D R M r pitch : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST)
    (h : Bounds cfg st ae env dim off D R M r pitch v hi base body p)
    (k : Nat) (hk : k < hi.eval env ae) :
    0 ≤ resourceAmp cfg st ae env dim v hi base body p k ∧
      resourceAmp cfg st ae env dim v hi base body p k ≤ (576 : ℝ)^(merged body).length := by
  have hkEnd : r + pitch*(k+1) ≤ M :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left pitch (by omega)) r).trans h.end_before_workspace
  have hl := ScopedCheckedRunIntervals.layout cfg (inside st v hi p)
    ((v, k) :: env) ae dim D base body
    (by simpa only [h.data_offset k hk] using h.source_check k hk) h.backend
    (h.ancillas_after_data k hk)
    ((h.ancillas_before_records k hk).trans (by
      rw [h.record_start k hk]
      exact h.record_floor.trans (Nat.le_add_right _ _)))
    (by rw [h.record_start k hk, h.record_width, h.workspace k hk]
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hkEnd)
    (by rw [h.workspace k hk]; exact h.workspace_bounded)
  have hlen : (items cfg (inside st v hi p) base body).length = (merged body).length := by
    simpa only [List.length_map] using congrArg List.length
      (ScopedRunAllocation.rotations_items cfg base (inside st v hi p) (merged body))
  refine ⟨PrimitiveRunAmplification.itemsFactor_nonneg _ _ _ _ _, ?_⟩
  simpa only [resourceAmp, runFactor, hlen] using
    PrimitiveAmplificationBounds.itemsFactor_le_576_pow cfg ((v, k) :: env) ae dim
      (items cfg (inside st v hi p) base body) hl.ready.resources

/-- This ceiling depends only on the merged body length, iteration count, and reserved
record pitch. A specification client compares scalar expressions, not matrix norms. -/
theorem inherited_le (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim off D R M r pitch : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST)
    (h : Bounds cfg st ae env dim off D R M r pitch v hi base body p) :
    ampFoldL (resourceAmp cfg st ae env dim v hi base body p)
        (List.range (hi.eval env ae)).reverse 1 *
      ExactChannelBounds.factor (resetChain dim (pool M r (r + pitch * hi.eval env ae))) ≤
        ((576 : ℝ)^(merged body).length)^(hi.eval env ae) *
          (2 : ℝ)^(1 + pitch * hi.eval env ae) := by
  have hB := ErrorBudgetComposition.ampFoldL_one_le
    (resourceAmp cfg st ae env dim v hi base body p) (List.range (hi.eval env ae)).reverse
    ((576 : ℝ)^(merged body).length) (by positivity) (by
      intro k hk
      exact iteration_le cfg st ae env dim off D R M r pitch v hi base body p h k
        (List.mem_range.mp (List.mem_reverse.mp hk)))
  have hW := ResetAmplification.resetChain_factor_le dim (pool M r (r + pitch * hi.eval env ae))
    (pool_bounds dim M r _ h.end_before_workspace h.workspace_bounded)
  have hlen : (pool M r (r + pitch * hi.eval env ae)).length = 1 + pitch * hi.eval env ae := by
    simp only [pool, List.length_cons, List.length_range']
    omega
  simpa only [List.length_reverse, List.length_range, hlen] using
    mul_le_mul hB hW (ExactChannelBounds.factor_nonneg _) (by positivity)

#verify_clean iteration_le
#verify_clean inherited_le

end FormalRV.QParamSpecPPM.ScopedCheckedLoopAmplification
