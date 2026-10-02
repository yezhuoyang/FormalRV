import FormalRV.Examples.CompilerExport.GuardedOverwriteControls

/-! A skipped overwrite reserves storage without switching the observed logical port. -/
namespace FormalRV.CompilerArtifactTests.GuardedOverwriteRegression

open FormalRV.Compile
open GuardedOverwriteModel
open ObservedPreparationExecution

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def guardTree : GuardedTargetExecution.Action :=
  .guard [(0, 2)] (.seq (.atom (.preparation .yState "LogicalAncilla" (1, 2))) .skip)

/-- The active port follows the actual incoming measurement bit. Both branches reserve two
blocks, and neither branch changes the classical measurement result. -/
theorem executed_guard_cursor (physical : TargetExecution.State Density) :
    (GuardedExecutionSimulation.run tracked guardTree ⟨c2, physical⟩).map
      (fun state ↦ (state.cursor, state.physical.outcomes)) =
        [(finalCursor (physical.outcomes (0, 2)), physical.outcomes)] := by
  cases hb : physical.outcomes (0, 2) <;>
    simp [guardTree, GuardedExecutionSimulation.run, hb, tracked, physicalLeaf, TargetExecution.densityLeaf,
      PreparationExecution.delivery, nextCursor, finalCursor,
      GuardedObservation.State.reserve, GuardedExecutionSimulation.reservations]
  rfl

theorem same_reservation_different_ports :
    (finalCursor false).reserved = (finalCursor true).reserved ∧
    (finalCursor false).addressing.ancilla 0 ≠ (finalCursor true).addressing.ancilla 0 := by
  constructor
  · rfl
  · decide

def separated : Density := fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

theorem old_port_zero : (PreparationRebindControls.obsFirst.run separated) 0 0 = 1 := by
  norm_num [Kraus.run, PreparationRebindControls.obsFirst, separated, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_succ, finProdFinEquiv]
  norm_num [show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 3).succ ≠ 1 by decide]

theorem new_port_one : (PreparationRebindControls.obsSecond.run separated) 0 0 = 0 := by
  norm_num [Kraus.run, PreparationRebindControls.obsSecond, separated, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_succ, finProdFinEquiv]

/-- Regression against selecting the decoder by the allocation counter. This gives the
wrong logical state on the skipped branch, even though its allocation count is correct. -/
theorem reserved_decoder_is_wrong :
    (observations (finalCursor false).addressing).run separated ≠
      (PreparationRebindControls.observations (finalCursor false).ports).run separated := by
  intro wrong
  have h := congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℂ ↦ matrix 0 0) wrong
  change (PreparationRebindControls.obsFirst.run separated) 0 0 =
    (PreparationRebindControls.obsSecond.run separated) 0 0 at h
  rw [old_port_zero, new_port_one] at h
  exact one_ne_zero h

#verify_clean executed_guard_cursor
#verify_clean same_reservation_different_ports
#verify_clean old_port_zero
#verify_clean new_port_one
#verify_clean reserved_decoder_is_wrong

end FormalRV.CompilerArtifactTests.GuardedOverwriteRegression
