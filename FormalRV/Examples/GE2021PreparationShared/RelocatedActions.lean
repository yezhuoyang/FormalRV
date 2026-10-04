import FormalRV.Examples.GE2021PreparationShared.RelocatedBlock
import FormalRV.QParamSpecSys.CallContracts.LocalProofNormalization

/-! Match the parsed parametric caller's opaque actions to the saved preparation proof.
The address transport preserves borrowed ownership and private workspace throughout each call. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedActions
open FormalRV.System.SysProg QParamSpecSys Materialize
open EncoderInput (env)
open RelocatedSource
open IdentityTransport
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

def move (abase sbase : Nat) := PublicOffsetRouting.action env
  (RetainedRelocation.quantum abase) (RetainedRelocation.classical sbase)

theorem borrowed (base data ancilla sbase : Nat) :
    PlacementMemory.borrowed (data+base) (ancilla+base) =
      (PlacementMemory.borrowed data ancilla).map (RetainedRelocation.rho base sbase).qubit := by
  simp only [PlacementMemory.borrowed, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro key member
  have present := GE2021Round.LeafInput.borrowed_data.mem_iff.mp member
  obtain ⟨i, legal, rfl⟩ := List.mem_map.mp present
  have inside := List.mem_range.mp legal
  simp only [PlacementMemory.mapping, BorrowedAncillaPlacement.borrowed _ _ _ _ inside]
  change (Reg.anc, data+base+i) = (Reg.anc, data+i+base)
  congr 1
  omega

theorem private_keys (base data ancilla sbase : Nat) :
    PlacementMemory.privateKeys (data+base) (ancilla+base) =
      (PlacementMemory.privateKeys data ancilla).map (RetainedRelocation.rho base sbase).qubit := by
  rw [PlacementMemory.private_range, PlacementMemory.private_range, List.map_map]
  apply List.map_congr_left
  intro i _
  change (Reg.anc, ancilla+base+i) = (Reg.anc, ancilla+i+base)
  congr 1
  omega

theorem summary (base sbase data ancilla epoch : Nat) :
    PlacementMemory.summary (data+base) (ancilla+base) epoch =
      frameSummary (RetainedRelocation.rho base sbase)
        (PlacementMemory.summary data ancilla epoch) := by
  simp only [PlacementMemory.summary, frameSummary, List.map_nil,
    borrowed base data ancilla sbase, private_keys base data ancilla sbase]

theorem batch (abase sbase batch : Nat) :
    (RelocatedBlock.batchActions abase sbase batch).map (LocalProofNormalization.action env) =
      (PreparationMemory.actions [] batch).map (move abase sbase) := by
  simp only [RelocatedBlock.batchActions, PreparationMemory.actions, CallMemoryIterations.actions,
    CallMemoryClosedFamily.body, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro i _
    change [CallMemory.Action.call (PlacementMemory.summary abase
      ((batch*3+i)*728+729+abase) (PreparationLoop.epoch batch i))] =
        [CallMemory.Action.call (frameSummary (RetainedRelocation.rho abase sbase)
          (PreparationMemory.summaries batch i))]
    exact congrArg (fun value ↦ [CallMemory.Action.call value])
      (by simpa only [Nat.zero_add] using
        summary abase sbase 0 ((batch*3+i)*728+729) (PreparationLoop.epoch batch i))
  · exact congrArg (fun op ↦ [CallMemory.Action.primitive op])
      (RelocatedOperations.decode abase sbase batch)

theorem normalized (abase sbase : Nat) :
    (RelocatedBlock.actions abase sbase).map (LocalProofNormalization.action env) =
      (RetainedPreparation.block [] (by rfl)).actions.map (move abase sbase) := by
  change _ = (AllocationLoop.operations.map CallMemory.Action.primitive ++
    ((EncoderInput.operations.map (instantiateOp [] 0)).map CallMemory.Action.primitive ++
      (PreparationMemory.block [] [] (by rfl)).actions)).map _
  rw [WholeSource.normalized, PreparationMemory.exact_actions]
  simp only [RelocatedBlock.actions, List.map_append, List.map_map,
    Function.comp_def, LocalProofNormalization.action, move, PublicOffsetRouting.action,
    List.append_assoc]
  have alloc := congrArg (List.map CallMemory.Action.primitive)
    (RelocatedOperations.allocation abase sbase)
  have encoder := congrArg (List.map CallMemory.Action.primitive)
    (RelocatedOperations.encoder abase sbase)
  simp only [List.map_map, Function.comp_def, RelocatedOperations.move] at alloc encoder
  rw [alloc, encoder]
  apply congrArg (List.append _)
  apply congrArg (List.append _)
  simp only [CallMemoryIterations.actions, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact batch abase sbase i

theorem operations (abase sbase : Nat) :
    (RelocatedSource.operations abase sbase).map (OperandNormalization.operation env) =
      RetainedPreparation.ops.map (RelocatedOperations.move abase sbase) := by
  simp only [RelocatedSource.operations, RetainedPreparation.ops, List.map_append,
    RelocatedOperations.allocation, RelocatedOperations.encoder, RelocatedOperations.maintenance]

noncomputable def movedProof (abase sbase : Nat) :=
  RetainedStorage.proof.rebind (RetainedRelocation.rho abase sbase)
    (RegisterOffset.images env (RetainedRelocation.quantum abase)
      (RetainedRelocation.classical sbase) _)
    (PublicOffsetRouting.actions env (RetainedRelocation.quantum abase)
      (RetainedRelocation.classical sbase) _)

noncomputable def normalizedProof (abase sbase : Nat) :
    CallContractAssembly.LocalProof Input.timing env RetainedInput.fields
      "prepareYReturn" 0 11396320
      ((RelocatedSource.operations abase sbase).map (OperandNormalization.operation env))
      ((RelocatedBlock.actions abase sbase).map (LocalProofNormalization.action env)) :=
  LocalProofNormalization.transport (movedProof abase sbase) _ _
    (operations abase sbase) (normalized abase sbase)

noncomputable def proof (abase sbase : Nat) :
    CallContractAssembly.LocalProof Input.timing env RetainedInput.fields
      "prepareYReturn" 0 11396320
      (RelocatedSource.operations abase sbase) (RelocatedBlock.actions abase sbase) :=
  LocalProofNormalization.proof _ _ (normalizedProof abase sbase)

theorem public_memory (abase sbase : Nat) :
    GadgetInterfaceSpec.Matches (RetainedRelocation.declaration abase sbase) env
      (SourceServices.memorySummary (proof abase sbase).storage (proof abase sbase).memory) := by
  rw [proof, LocalProofNormalization.summary, normalizedProof,
    LocalProofNormalization.transport_summary]
  rw [movedProof, LocalProofNormalization.rebind_summary]
  exact PublicOffsetInterface.memory (RetainedRelocation.quantum abase)
    (RetainedRelocation.classical sbase) RetainedStorage.public_memory

theorem routing (abase sbase : Nat) :
    PublicRoutingContract.Admitted Input.timing env (RelocatedBlock.actions abase sbase) := by
  apply PublicOffsetRouting.admitted OperandNormalization.identity
    (LocalProofNormalization.actions env (RelocatedBlock.actions abase sbase))
  rw [normalized]
  exact PublicOffsetRouting.admitted (RetainedRelocation.rho abase sbase)
    (PublicOffsetRouting.actions env (RetainedRelocation.quantum abase)
      (RetainedRelocation.classical sbase) _) RetainedRouting.admitted

noncomputable def protocol (abase sbase : Nat) :
    PublicProtocolContract.Certificate (RetainedRelocation.declaration abase sbase) Input.timing env
      0 11396320 (RelocatedSource.operations abase sbase) := by
  apply PublicProtocolNormalization.certificate
  rw [operations]
  exact PublicOffsetProtocol.certificate (RetainedRelocation.quantum abase)
    (RetainedRelocation.classical sbase) RetainedRecords.certificate (by rfl) RetainedClock.nonempty

#verify_clean borrowed
#verify_clean private_keys
#verify_clean summary
#verify_clean batch
#verify_clean normalized
#verify_clean operations
#verify_clean movedProof
#verify_clean normalizedProof
#verify_clean proof
#verify_clean public_memory
#verify_clean routing
#verify_clean protocol
end FormalRV.Examples.GE2021PreparationShared.RelocatedActions
