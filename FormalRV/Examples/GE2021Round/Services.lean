import FormalRV.Examples.GE2021Round.LeafStorage
import FormalRV.Examples.GE2021Round.LeafServices
import FormalRV.QParamSpecSys.CallContracts.KnownCallAssembly
import FormalRV.QParamSpecSys.CallContracts.LocalContractOperations
import FormalRV.QParamSpecSys.CallMemory.ClosedCallerSuffix

/-! Saved phase of the canonical certificate for the fixed distance-27 extraction leaf.
The source call remains intact. This local unit is not the complete paper program. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.memoryAssembly.progressFile "compiler/_scratch/resource-review/ge2021-round-caller-memory.txt"

def child := PrimitiveSourceAssembly.block (timing := timing) (fields := specFields)
  (extra := VerifiedResources.factoryDemand factories) LeafInput.source LeafInput.plain

def callProof := LocalContractOperations.localProof LeafStorage.localProof
  (child.groups.flatMap GadgetServices.CertifiedGroup.ops)
  (PrimitiveSourceAssembly.exact_ops LeafInput.source LeafInput.plain).symm

def callBlock : SourceServices.Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [] [] 0
    (.call "surfaceRound" [.lit 0, .lit 0, .lit 0] ⟨.lit 0, .ns⟩) :=
  KnownCallAssembly.close (gadget := LeafInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl)
    child LeafServices.profile (by decide +kernel)
    (by
      change ReservationAdmission.parentFits
        (PrimitiveServiceGroups.groups timing program.env (VerifiedResources.factoryDemand factories)
          LeafInput.leafOps) LeafServices.parent = true
      rw [PrimitiveServiceGroups.parent_eq]
      exact LeafServices.admitted) callProof

def compactCall := CallSummaryAssembly.withActions callBlock [.call LeafStorage.summary] (by
  change [CallMemory.Action.call (SourceServices.memorySummary callProof.storage callProof.memory)] = _
  rw [callProof, LocalContractOperations.summary_preserved]
  change [CallMemory.Action.call (SourceServices.memorySummary LeafStorage.storage
    LeafStorage.localProof.memory)] = _
  rw [LeafStorage.summary_exact])

def decoderBlock : SourceServices.Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [] [] 0 (.op LeafInput.decoder) :=
  PrimitiveSourceAssembly.block (ops := [LeafInput.decoder])
    (.op (by decide +kernel)) (by rfl)

def source_block : SourceServices.Block timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) [] [] 0 program.body :=
  ⟨compactCall.groups ++ decoderBlock.groups, compactCall.actions ++ decoderBlock.actions,
    .seq compactCall.layout decoderBlock.layout, compactCall.registry.append decoderBlock.registry⟩

#verify_clean source_block

def caller_actions : List CallMemory.Action := [.call LeafStorage.summary, .primitive LeafInput.decoder]

theorem caller_actions_exact : caller_actions = source_block.actions := by rfl

theorem caller_scope : CallMemoryClosedFamily.Scope (VerifiedResources.dataInputs 729)
    LeafStorage.summary := by
  apply ClosedCallerAssembly.full_scope (VerifiedResources.dataInputs_unique 729) LeafInput.borrowed_data
  · change Lifetimes.unique LeafStorage.privateKeys = true
    have keys : LeafStorage.privateKeys = (List.range 728).map (fun i ↦ (Reg.anc, i)) := by rfl
    rw [keys]
    exact decide_eq_true (List.nodup_range.map
      (fun _ _ equal ↦ congrArg Prod.snd equal))
  · intro key member input
    have other : LeafStorage.privateKeys.all (fun item ↦ decide (item.1 ≠ Reg.data)) = true := by
      decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp other key member))
      ((ClosedCallMemoryOne.mem_data 729 key).mp input).1
  · decide +kernel
  · rfl

def caller_return := CallMemoryClosedFamily.returned
  (CallMemory.initial (VerifiedResources.dataInputs 729)) LeafStorage.summary

def caller_memory : CallMemory.Certificate timing program.env caller_actions
    (VerifiedResources.dataInputs (totals.data.eval program.env)) where
  final := ClosedCallerAssembly.passiveAfter program.env caller_return LeafInput.decoder
  executed := by
    rw [CallEventOrder.canonical program.env caller_actions (by decide +kernel)]
    apply ClosedCallerAssembly.append_step
      (CallMemoryClosedFamily.roundtrip timing program.env 0
        (CallMemoryClosedFamily.initial_closed (VerifiedResources.dataInputs 729) 729
          (by decide +kernel)) caller_scope (Nat.zero_le _))
    have healthy := ClosedCallerSuffix.returned_healthy
      (ClosedCallerSuffix.initial_healthy (VerifiedResources.dataInputs 729)) LeafStorage.summary
    exact ClosedCallerAssembly.passive_step rfl healthy.1 healthy.2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  uniqueInputs := VerifiedResources.dataInputs_unique 729
  closed := rfl

def source_memory := CallMemoryAssembly.reindex caller_memory source_block.actions caller_actions_exact

#verify_clean source_memory
#verify_clean caller_scope
#verify_clean caller_actions_exact

def source_peak : Nat := 1358

def source_services : SourceServices.Certificate timing
    (VerifiedResources.factoryDemand factories) specFields supply program :=
  SourceAdmissionAssembly.ofPeak timing (VerifiedResources.factoryDemand factories) specFields
    supply program source_block (by decide +kernel) (by decide +kernel)
    totals (by decide +kernel) (by decide +kernel) budget (by decide +kernel)
    source_memory source_peak (by decide +kernel) (by decide +kernel) (by decide +kernel)

#verify_clean source_services

end FormalRV.Examples.GE2021Round.Resource
