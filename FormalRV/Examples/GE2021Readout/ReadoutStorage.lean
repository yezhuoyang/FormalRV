import FormalRV.Examples.GE2021Readout.ReadoutPorts
import FormalRV.Examples.GE2021Readout.ReadoutReservedPeak
import FormalRV.QParamSpecSys.CallLeases.CallMemoryPermutedInputs

/-! Seal the readout storage boundary using its saved physical execution and opaque child
reservations. No interpreter is evaluated here. The caller receives exact ports and readiness,
the historical peak, and the proof that every private lease and nested frame has been released. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutStorage
open FormalRV.System.SysProg QParamSpecSys Lifetimes
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem returned_keys : ReadoutFile.physical.ledger.live.map Lease.key =
    VerifiedResources.dataInputs 2187 :=
  LifetimeInputOrder.returned_order ReadoutFile.physical.lifetime
    (LifetimeSelectionReturn.private_data 2187 ReadoutPorts.private_data)
    (by simp [initial, List.map_map, Function.comp_def])
    ReadoutExecution.execution.choose_spec.1.ports

theorem no_release : (ReadoutAssembly.rootOps.flatMap (releasedKeys Input.program.env)).all
    (fun key ↦ !(VerifiedResources.dataInputs 2187).contains key) = true := by
  apply List.all_eq_true.mpr
  intro key member
  obtain ⟨op, present, released⟩ := List.mem_flatMap.mp member
  have absent : key ∉ VerifiedResources.dataInputs 2187 := by
    intro input
    exact (LifetimeSelectionReturn.private_data 2187 ReadoutPorts.private_data
      op present key input).1 released
  simpa using absent

theorem preserved : CallLifetimeContract.preservesInputs Input.program.env
    (VerifiedResources.dataInputs 2187) ReadoutAssembly.rootOps ReadoutFile.physical.ledger = true :=
  PermutedPrimitiveStorage.preserves_of_keys no_release returned_keys

theorem no_private : CallLifetimeContract.retained (VerifiedResources.dataInputs 2187)
    ReadoutFile.physical.ledger = [] := PermutedPrimitiveStorage.no_private_of_keys returned_keys

theorem ready : ReadoutFile.physical.ledger.live.all
    (fun lease ↦ decide (lease.busyUntil ≤ 116787945)) = true := by
  apply List.all_eq_true.mpr
  intro lease member
  exact decide_eq_true (ReadoutExecution.execution.choose_spec.1.ready.ready lease member)

theorem windows : ReadoutAssembly.rootOps.all (fun op ↦ decide
    (0 ≤ op.startAt.toNs Input.program.env ∧ op.startAt.toNs Input.program.env +
      opHoldNsAt Input.timing Input.program.env op.kind ≤ 116787945)) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have upper := (TextResourceAudit.completion_le_iff _ _ _ _).mp
    ReadoutFile.physical_bounds.2.2 _ (List.mem_map.mpr ⟨op, member, rfl⟩)
  exact decide_eq_true ⟨Nat.zero_le _, upper.trans (by decide)⟩

noncomputable def storage : CallLifetimeContract.Certificate Input.timing Input.program.env
    Input.programFields "readout" 0 116787945 ReadoutAssembly.rootOps :=
  PermutedPrimitiveStorage.ofRun ReadoutFile.physical.lifetime
    (PrimitiveCallMemoryPorts.events ReadoutFile.physical.lifetime) ReadoutPorts.exact_ports
    Input.budget (by decide +kernel) 0 (by decide +kernel)
    (VerifiedResources.dataInputs_unique 2187)
    (ReadoutFile.physical_bounds.2.1.trans (by decide +kernel))
    (by decide) (by decide +kernel) windows preserved (by rw [no_private]; rfl) ready

theorem storage_peak : storage.ledger.peak = ReadoutFile.physical.ledger.peak :=
  LifetimePermutedInputs.exact_peak ReadoutFile.physical.lifetime ReadoutPorts.exact_ports

theorem storage_returns : (storage.ledger.live.map Lease.key).Perm
    (VerifiedResources.dataInputs 2187) := by
  have same := (LifetimePermutedInputs.transport ReadoutFile.physical.lifetime
    ReadoutPorts.exact_ports).returned
  rw [returned_keys] at same
  exact same

noncomputable def memory := CallMemoryPermutedInputs.transport ReadoutReservedMemory.certificate
  ReadoutPorts.exact_ports

theorem memory_peak : memory.final.peak = 2871 :=
  (CallMemoryPermutedInputs.peak ReadoutReservedMemory.certificate ReadoutPorts.exact_ports).trans
    ReadoutReservedPeak.exact_peak

noncomputable def localProof : CallContractAssembly.LocalProof Input.timing Input.program.env
    Input.programFields "readout" 0 116787945 ReadoutAssembly.rootOps
      ReadoutSourceLayout.root.actions where
  storage := storage
  memory := memory
  memoryBound := by rw [memory_peak]; change 2871 ≤ Input.budget.qubits; decide +kernel
  physicalBound := by rw [storage_peak, memory_peak]; exact ReadoutFile.physical_bounds.2.1
  returns := ((CallMemoryPermutedInputs.returned ReadoutReservedMemory.certificate
    ReadoutPorts.exact_ports).trans ReadoutReservedMemory.returned.ports).trans storage_returns.symm

theorem canonical_checker : CallContractAssembly.LocalProof.certify storage
    ReadoutSourceLayout.root.actions = some localProof :=
  CallContractAssembly.LocalProof.certify_eq localProof

#verify_clean returned_keys
#verify_clean no_release
#verify_clean preserved
#verify_clean no_private
#verify_clean ready
#verify_clean windows
#verify_clean storage
#verify_clean storage_peak
#verify_clean storage_returns
#verify_clean memory
#verify_clean memory_peak
#verify_clean localProof
#verify_clean canonical_checker
end FormalRV.Examples.GE2021Readout.ReadoutStorage
