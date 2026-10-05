import FormalRV.Examples.EncoderPhase.InterleavedControls
import FormalRV.Examples.EncoderPhase.PreparationPlanControls
import FormalRV.Compile.System.Physical.SystemInitializedPlan

/-! Initialization controls vary arena width and reset inventory. Quantum coverage does not
certify resource admission: repeated resets are a channel law, not duplicate allocations. -/
namespace FormalRV.Examples.EncoderPhase.ResetCoverageControls

set_option autoImplicit false

open Matrix FormalRV.Compile SystemPhysicalInstrument PreparationExecution

/-- One proof covers every width, including the empty arena, in reverse wire order. -/
theorem reverse_arena (width : Nat)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetWires (List.finRange width).reverse ρ =
      trace ρ • pureDensity (EncoderZeroState.state width) := by
  apply SystemResetCoverage.complete
  intro q
  simp

/-- Redundant resets do not alter initialization; machine ownership must still be checked. -/
theorem redundant_resets (width : Nat) (extra : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetWires (extra ++ (List.finRange width).reverse ++ extra) ρ =
      trace ρ • pureDensity (EncoderZeroState.state width) := by
  apply SystemResetCoverage.complete
  intro q
  simp

theorem inventories_checked :
    SystemResetCoverage.covers ([] : List (Fin 0)) = true ∧
    SystemResetCoverage.covers [(0 : Fin 1)] = true ∧
    SystemResetCoverage.covers [(4 : Fin 5), 0, 2, 1, 3, 2] = true ∧
    SystemResetCoverage.covers [(5 : Fin 6), 3, 1, 0, 2, 4] = true := by
  decide +kernel

theorem missing_wire_rejected :
    SystemResetCoverage.covers PreparationPlanControls.partialPlan.prepared = false := by
  decide +kernel

theorem contiguous_interleaved_cut_rejected :
    let plan := (SystemPreparationPlan.read InterleavedAllocation.env PhysicalExecution.block
      InterleavedAllocation.ops).get (by decide +kernel)
    SystemResetCoverage.covers plan.prepared = false := by
  decide +kernel

theorem automatically_initialized (ops : List FormalRV.System.SysProg.SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops,
      SplitAllocation.ops, InterleavedAllocation.ops]) :
    (SystemInitializedPlan.readMixed Automatic.env PhysicalExecution.block ops).isSome := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem incomplete_readers_reject :
    (SystemInitializedPlan.readContiguous Automatic.env PhysicalExecution.block
      PreparationPlanControls.incompleteOps).isNone ∧
    (SystemInitializedPlan.readMixed Automatic.env PhysicalExecution.block
      PreparationPlanControls.incompleteOps).isNone ∧
    (SystemInitializedPlan.readContiguous Automatic.env PhysicalExecution.block
      InterleavedAllocation.ops).isNone := by
  decide +kernel

#verify_clean reverse_arena
#verify_clean redundant_resets
#verify_clean inventories_checked
#verify_clean missing_wire_rejected
#verify_clean contiguous_interleaved_cut_rejected
#verify_clean automatically_initialized
#verify_clean incomplete_readers_reject

end FormalRV.Examples.EncoderPhase.ResetCoverageControls
