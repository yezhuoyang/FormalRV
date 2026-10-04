import FormalRV.Examples.GE2021PreparationShared.RelocatedSource
import FormalRV.Examples.GE2021PreparationShared.PlacementRelocation
import FormalRV.QParamSpecSys.SourceAssembly.MaterializedClock

/-! Bridge the actual parametric preparation expansion to the saved implementation
contract. Proofs distribute over syntax and loop families; no execution or large
source-equality computation occurs when bases or the entry epoch change. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedOperations
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open RelocatedSource
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def move (abase sbase : Nat) :=
  RegisterOffset.operation env (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)

theorem allocation (abase sbase : Nat) :
    (allocationOps abase sbase).map (OperandNormalization.operation env) =
      AllocationLoop.operations.map (move abase sbase) := by
  simp only [allocationOps, AllocationLoop.operations, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [List.map_cons, List.map_nil]
  apply congrArg List.singleton
  exact primitive_normalized abase sbase (i*400) (locals := [("rv_prepare_batch", i)])
    (op := AllocationLoop.raw) ⟨rfl, rfl⟩ (by rfl)

theorem encoder (abase sbase : Nat) :
    (encoderOps abase sbase).map (OperandNormalization.operation env) =
      EncoderInput.operations.map (move abase sbase) := by
  rw [← WholeSource.normalized]
  -- Rewrite only the right-hand trace; the saved normalization also fixes timestamps.
  simp only [encoderOps, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  have closed := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp EncoderInput.normalized op member)).1
  exact primitive_normalized abase sbase 0 (locals := []) ⟨rfl, rfl⟩ closed

theorem round (abase sbase batch index : Nat) :
    (roundOps abase sbase batch index).map (OperandNormalization.operation env) =
      (PreparationProtocol.roundOps [] batch index).map (move abase sbase) := by
  simpa only [Nat.zero_add] using PlacementRelocation.normalized 0
    ((batch*3+index)*728+729) ((batch*3+index)*728) abase sbase (PreparationLoop.epoch batch index)

theorem decode (abase sbase batch : Nat) :
    OperandNormalization.operation env (decoder abase sbase batch) =
      move abase sbase (PreparationProtocol.decoder [] batch) :=
  primitive_normalized abase sbase (1073400*batch) (locals := [("rv_maint_decode", batch)])
    (op := PreparationLoop.decoder) ⟨rfl, rfl⟩ (by rfl)

theorem batch (abase sbase index : Nat) :
    (batchOps abase sbase index).map (OperandNormalization.operation env) =
      (PreparationProtocol.batchOps [] index).map (move abase sbase) := by
  change ((List.range 3).flatMap (roundOps abase sbase index) ++ [decoder abase sbase index]).map _ =
    ((List.range 3).flatMap (PreparationProtocol.roundOps [] index) ++ [PreparationProtocol.decoder [] index]).map _
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, decode]
  congr 1
  apply List.flatMap_congr
  intro i _
  exact round abase sbase index i

theorem maintenance (abase sbase : Nat) :
    (maintenanceOps abase sbase).map (OperandNormalization.operation env) =
      (PreparationProtocolSource.operations []).map (move abase sbase) := by
  change ((List.range 9).flatMap (batchOps abase sbase)).map _ =
    ((List.range 9).flatMap (PreparationProtocol.batchOps [])).map _
  simp only [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact batch abase sbase i

theorem normalized (abase sbase : Nat) :
    (operations abase sbase).map (OperandNormalization.operation env) =
      RetainedRelocation.operations abase sbase 0 := by
  have zero : RetainedPreparation.ops.map (ClockTranslation.operation env 0) = RetainedPreparation.ops :=
    MaterializedClock.zero (RetainedPreparation.source [] (by rfl))
  rw [RetainedRelocation.operations, zero]
  simp only [operations, RetainedPreparation.ops, List.map_append, allocation, encoder, maintenance, move]

def atEpoch (abase sbase epoch : Nat) :=
  (operations abase sbase).map (ClockTranslation.operation env epoch)

theorem source (abase sbase epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands RelocationInput.program.gadgets [] (bindings abase sbase) active epoch
      RelocationInput.gadget.body (atEpoch abase sbase epoch) := by
  simpa only [Nat.zero_add] using MaterializedClock.shift (RelocatedSource.source abase sbase active fresh) epoch

theorem normalized_epoch (abase sbase epoch : Nat) :
    (atEpoch abase sbase epoch).map (OperandNormalization.operation env) =
      RetainedRelocation.operations abase sbase epoch := by
  unfold atEpoch
  rw [show ((operations abase sbase).map (ClockTranslation.operation env epoch)).map
      (OperandNormalization.operation env) =
      ((operations abase sbase).map (OperandNormalization.operation env)).map
        (ClockTranslation.operation env epoch) by
    simp only [List.map_map, Function.comp_def, OperandNormalization.operation, RegisterOffsetEquations.clock]]
  have zero : RetainedPreparation.ops.map (ClockTranslation.operation env 0) = RetainedPreparation.ops :=
    MaterializedClock.zero (RetainedPreparation.source [] (by rfl))
  rw [normalized, RetainedRelocation.operations, zero]
  simp only [RetainedRelocation.operations, List.map_map, Function.comp_def, RegisterOffsetEquations.clock]

#verify_clean allocation
#verify_clean encoder
#verify_clean round
#verify_clean decode
#verify_clean batch
#verify_clean maintenance
#verify_clean normalized
#verify_clean source
#verify_clean normalized_epoch
end FormalRV.Examples.GE2021PreparationShared.RelocatedOperations
