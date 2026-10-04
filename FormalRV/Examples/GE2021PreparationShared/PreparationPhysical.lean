import FormalRV.Examples.GE2021PreparationShared.PreparationMemory
import FormalRV.QParamSpecSys.CallExecution.SavedStorageRule

/-! Physical maintenance execution by the saved extraction contract. The two
loop rules quantify over indices; no extraction or loop instance is evaluated.
Decoder memory passivity does not discharge its separate protocol/service checks. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationPhysical
open FormalRV.System.SysProg QParamSpecSys Materialize
open CallMemoryRuleAssembly CallMemoryPortTransport PrimitiveCallMemoryPorts
open PreparationProtocol PreparationLoopMemory
open PreparationLoop (epoch)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem iteration_actions (body : Nat → List SysOp) (count : Nat) :
    CallMemoryIterations.actions (fun i ↦ (body i).map CallMemory.Action.primitive) count =
      (PublicRecordIterations.operations body count).map CallMemory.Action.primitive :=
  SavedStorageRule.iteration_actions body count

theorem round_rule (globals : Bindings) (batch round : Nat) :
    Rule Input.timing (envOf globals)
      (CallMemory.events (envOf globals) ((roundOps globals batch round).map CallMemory.Action.primitive))
      resident resident (epoch batch round) (epoch batch (round+1)) 1358 := by
  have separate := PreparationLoop.borrowed_private_separate batch round
  have saved := SavedStorageRule.closed (PlacementContract.storage globals 0
    ((batch*3+round)*728+729) ((batch*3+round)*728) (epoch batch round) separate)
    (PlacementContract.peak globals 0 ((batch*3+round)*728+729) ((batch*3+round)*728)
      (epoch batch round) separate).le
    (PlacementContract.no_private_returns globals 0 ((batch*3+round)*728+729) ((batch*3+round)*728)
      (epoch batch round) separate)
  change Rule Input.timing (envOf globals)
    (CallMemory.events (envOf globals) ((roundOps globals batch round).map CallMemory.Action.primitive))
    (SourceServices.localInputs (envOf globals) (roundOps globals batch round))
    (SourceServices.localInputs (envOf globals) (roundOps globals batch round))
    (epoch batch round) (epoch batch round+353800) 1358 at saved
  have inputs := PlacementMemory.ports globals 0 ((batch*3+round)*728+729)
    ((batch*3+round)*728) (epoch batch round) separate
  change SourceServices.localInputs (envOf globals) (roundOps globals batch round) = _ at inputs
  rw [inputs] at saved
  have ports : (PlacementMemory.borrowed 0 ((batch*3+round)*728+729)).Perm resident := by
    simpa only [Nat.zero_add] using PlacementMemory.borrowed_range 0 ((batch*3+round)*728+729)
  intro before incoming healthy
  obtain ⟨after, ran, ready, coherent⟩ := saved before (incoming.reorder ports.symm) healthy
  refine ⟨after, ran, ?_, coherent⟩
  have finish : epoch batch round + 353800 = epoch batch (round+1) := by unfold epoch; omega
  rw [finish] at ready
  exact ready.reorder ports

def piece (globals : Bindings) (batch i : Nat) : List CallMemory.Action :=
  if i < 3 then (roundOps globals batch i).map CallMemory.Action.primitive
  else [.primitive (decoder globals batch)]

def time (batch i : Nat) := if i ≤ 3 then epoch batch i else epoch (batch+1) 0

theorem decoder_rule (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    Rule Input.timing (envOf globals)
      (CallMemory.events (envOf globals) [.primitive (decoder globals batch)])
      resident resident (epoch batch 3) (epoch (batch+1) 0) 1358 := by
  have saved := CallMemoryRules.passive Input.timing (envOf globals) (decoder globals batch)
    resident (epoch batch 3) (epoch (batch+1) 0) 1358
    ⟨rfl, rfl, rfl, rfl⟩ (by rfl)
    (by rw [decoder_start globals batch legal])
    (by rw [decoder_start globals batch legal]; unfold epoch; omega)
    (by rw [resident_count]; decide) (by change decide (0 < (12000 : Nat)) = true; decide)
  intro before incoming healthy
  obtain ⟨after, ran, post⟩ := CallMemoryPortTransport.triple saved before incoming
  exact ⟨after, ran, post, run_coherent healthy ran⟩

theorem local_rule (globals : Bindings) (batch : Nat) (legal : batch < 9)
    (i : Nat) (inside : i < 4) :
    Rule Input.timing (envOf globals) (CallMemory.events (envOf globals) (piece globals batch i))
      resident resident (time batch i) (time batch (i+1)) 1358 := by
  by_cases round : i < 3
  · simpa only [piece, if_pos round, time, if_pos (by omega : i ≤ 3),
      if_pos (by omega : i+1 ≤ 3)] using round_rule globals batch i
  · have same : i = 3 := by omega
    subst i
    exact decoder_rule globals batch legal

theorem batch_actions (globals : Bindings) (batch : Nat) :
    CallMemoryIterations.actions (piece globals batch) 4 =
      (batchOps globals batch).map CallMemory.Action.primitive := by
  simp only [batchOps, rounds, PublicRecordIterations.operations, List.map_append,
    List.map_flatMap]
  change _ ++ (_ ++ (_ ++ (_ ++ []))) = (_ ++ (_ ++ (_ ++ []))) ++ _
  simp only [List.append_nil, List.append_assoc]
  rfl

theorem batch_rule (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    Rule Input.timing (envOf globals)
      (CallMemory.events (envOf globals) ((batchOps globals batch).map CallMemory.Action.primitive))
      resident resident (epoch batch 0) (epoch (batch+1) 0) 1358 := by
  have saved := CallMemoryRuleAssembly.iterations (piece globals batch) (fun _ ↦ resident)
    (time batch) 1358 4
    (by intro i j order; unfold time epoch; split_ifs <;> omega)
    (by intro i _; rw [resident_count]; decide) (local_rule globals batch legal)
  exact Eq.mp (congrArg (fun actions ↦ Rule Input.timing (envOf globals)
    (CallMemory.events (envOf globals) actions) resident resident
    (epoch batch 0) (epoch (batch+1) 0) 1358) (batch_actions globals batch)) saved

set_option maxRecDepth 2000 in
set_option maxHeartbeats 200000 in
theorem from_caller (globals : Bindings) :
    Rule Input.timing (envOf globals)
      (CallMemory.events (envOf globals)
        ((PreparationProtocolSource.operations globals).map CallMemory.Action.primitive))
      resident resident 1735720 11396320 1358 := by
  have saved := CallMemoryRuleAssembly.iterations
    (fun i ↦ (batchOps globals i).map CallMemory.Action.primitive)
    (fun _ ↦ resident) (fun i ↦ epoch i 0) 1358 9
    (by intro i j order; dsimp [epoch]; omega)
    (by intro i _; rw [resident_count]; decide) (batch_rule globals)
  have source : PreparationProtocolSource.operations globals =
      PublicRecordIterations.operations (batchOps globals) 9 := rfl
  have actions : CallMemoryIterations.actions
      (fun i ↦ (batchOps globals i).map CallMemory.Action.primitive) 9 =
      (PreparationProtocolSource.operations globals).map CallMemory.Action.primitive :=
    (iteration_actions (batchOps globals) 9).trans
      (congrArg (List.map CallMemory.Action.primitive) source.symm)
  have result := Eq.mp (congrArg (fun actions ↦ Rule Input.timing (envOf globals)
    (CallMemory.events (envOf globals) actions) resident resident 1735720 11396320 1358)
    actions) saved
  exact result

#verify_clean round_rule
#verify_clean iteration_actions
#verify_clean decoder_rule
#verify_clean local_rule
#verify_clean batch_actions
#verify_clean batch_rule
#verify_clean from_caller
end FormalRV.Examples.GE2021PreparationShared.PreparationPhysical
