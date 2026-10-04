import FormalRV.Examples.GE2021Readout.PreparationSurgeryResources
import FormalRV.QParamSpecSys.CallExecution.ReadyPortExecution
import FormalRV.QParamSpecSys.CallExecution.ExecutionFootprints

/-! The readout prefix with every resident data qubit counted. The 27-qubit local proof is
framed once for any number of untouched data qubits; no surgery round is replayed. -/
namespace FormalRV.Examples.GE2021Readout.ResidentSurgery
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Lifetimes
open ClosedExecutionEpoch
open SurgerySource (env)
open PreparationSurgeryResources (sourceOps physical)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def within (key : Key) : Prop := key.1 = .anc ∨ (key.1 = .data ∧ key.2 < 27)
instance (key : Key) : Decidable (within key) := inferInstanceAs (Decidable (_ ∨ _))

theorem preparation_footprint : ∀ op ∈ PreparationSource.localOps,
    ∀ key ∈ LifetimeFrame.touched env op, within key := by
  have checked : PreparationSource.localOps.all (fun op ↦
      (LifetimeFrame.touched env op).all (fun key ↦ decide (within key))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem surgery_footprint (round : Nat) : ∀ op ∈ SurgeryLeaf.operations round,
    ∀ key ∈ LifetimeFrame.touched env op, within key := by
  have checked : (SurgeryLeaf.operations round).all (fun op ↦
      (LifetimeFrame.touched env op).all (fun key ↦ decide (within key))) = true := by
    simp [SurgeryLeaf.operations, SurgeryLeaf.op, SurgeryLeaf.measure, SurgeryLeaf.anc,
      SurgeryLeaf.data, SurgeryLeaf.dataRange, LifetimeFrame.touched, LifetimeFrame.opened,
      allocationKeys, workspaceKeys, usedKeys, releasedKeys, keysOf, siteKeys, siteKeysAt,
      nexpr_eval, within, List.range_succ]
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem physical_footprint (epoch : Nat) : ∀ op ∈ physical epoch,
    ∀ key ∈ LifetimeFrame.touched env op, within key := by
  intro op member key touched
  rcases List.mem_append.mp member with preparation | surgery
  · obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp preparation
    exact preparation_footprint original localMember key touched
  · obtain ⟨shifted, loopMember, rfl⟩ := List.mem_map.mp surgery
    obtain ⟨round, _, roundMember⟩ := List.mem_flatMap.mp loopMember
    obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp roundMember
    exact surgery_footprint round original localMember key touched

theorem source_traffic (epoch : Nat) : ∀ op ∈ sourceOps epoch,
    ∀ key ∈ ProtocolFraming.traffic env op, key.1 = .c := by
  apply ExecutionFootprints.traffic_of_normalized
  rw [PreparationSurgeryResources.normalized]
  intro op member key touched
  rcases List.mem_append.mp member with preparation | surgery
  · obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp preparation
    change key ∈ ProtocolFraming.traffic env original at touched
    rw [PreparationExecution.no_traffic original localMember] at touched
    contradiction
  · obtain ⟨shifted, loopMember, rfl⟩ := List.mem_map.mp surgery
    obtain ⟨round, _, roundMember⟩ := List.mem_flatMap.mp loopMember
    obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp roundMember
    exact (SurgeryIterations.traffic round original localMember key touched).1

def foreign (n : Nat) : List Key := (List.range n).map (fun i ↦ (.data, 27 + i))
def inputs (n : Nat) := VerifiedResources.dataInputs (27 + n)
def outputs (n : Nat) := inputs n ++ (List.range 55).map (fun i ↦ (Reg.anc, i))

theorem split_inputs (n : Nat) : inputs n = PreparationExecution.inputs ++ foreign n := by
  simp [inputs, PreparationExecution.inputs, VerifiedResources.dataInputs, foreign,
    List.range_add, List.map_append, List.map_map, Function.comp_def]

theorem input_order (n : Nat) : (inputs n).Perm (foreign n ++ PreparationExecution.inputs) := by
  rw [split_inputs]
  exact List.perm_append_comm

theorem output_order (n : Nat) : (foreign n ++ SurgeryLeaf.inputs).Perm (outputs n) := by
  rw [outputs, split_inputs]
  simpa only [SurgeryLeaf.inputs, PreparationExecution.inputs, List.append_assoc] using
    (List.perm_append_comm (l₁ := foreign n) (l₂ := PreparationExecution.inputs)).append_right
      ((List.range 55).map (fun i ↦ (Reg.anc, i)))

theorem apart (n epoch : Nat) :
    LifetimeFraming.apart env (initial (foreign n)).live (sourceOps epoch) := by
  apply ExecutionFootprints.apart_normalized
  rw [PreparationSurgeryResources.normalized]
  intro op member key touched resident
  have covered := physical_footprint epoch op member key touched
  simp only [initial, List.map_map, Function.comp_def, List.map_id'] at resident
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp resident
  simp [within] at covered

noncomputable def localSaved := Classical.choose PreparationSurgeryResources.inhabited
theorem local_return : ReadyBoundary SurgeryLeaf.inputs 267840 82
    localSaved.memoryAfter localSaved.protocolAfter :=
  (Classical.choose_spec PreparationSurgeryResources.inhabited).1
theorem local_records : localSaved.protocolAfter.records.length = 54 :=
  (Classical.choose_spec PreparationSurgeryResources.inhabited).2

noncomputable def framed (n : Nat) :=
  ReadyPortExecution.framed localSaved (foreign n) (apart n 0)

theorem framed_return (n : Nat) : ReadyBoundary (foreign n ++ SurgeryLeaf.inputs) 267840
    ((foreign n).length + 82) (framed n).memoryAfter (framed n).protocolAfter :=
  ReadyPortExecution.framed_return localSaved local_return (foreign n) (apart n 0)

noncomputable def saved (n : Nat) := ReadyPermutedExecution.reorder (input_order n) (framed n)

theorem returns (n : Nat) : ReadyPortExecution.Boundary (outputs n) 267840 (n + 82)
    (saved n).memoryAfter (saved n).protocolAfter := by
  simpa only [foreign, List.length_map, List.length_range] using
    (ReadyPortExecution.reordered_return (framed n) (framed_return n)
      (input_order n)).reorder (output_order n)

theorem records (n : Nat) : (saved n).protocolAfter.records.length = 54 := by
  unfold saved
  rw [ReadyPermutedExecution.protocol_after]
  change ([] ++ localSaved.protocolAfter.records).length = 54
  exact local_records

theorem classical_records (n : Nat) : ∀ record ∈ (saved n).protocolAfter.records,
    record.key.1 = .c := by
  apply ExecutionFootprints.record_invariant (predicate := fun key ↦ key.1 = .c)
    (saved n).protocol
  · simp [Protocol.initial]
  · intro op member key written
    exact source_traffic 0 op member key (List.mem_append_right _ written)

/-- All resident data and returned ancillas coexist. This is an exact peak, not only a budget. -/
theorem peak (n : Nat) : (saved n).memoryAfter.peak = n + 82 := by
  have boundary := returns n
  have count := boundary.ports.length_eq
  have sane := boundary.ready.sane
  have bound := boundary.ready.peak
  simp only [outputs, inputs, VerifiedResources.dataInputs, List.length_append,
    List.length_map, List.length_range] at count sane
  omega

theorem machine (n : Nat) (supply : MachineContract.Supply)
    (room : n + 82 ≤ supply.qubits)
    (preparation : ∀ axis, PreparationResources.profile.capacity axis ≤
      MachineContract.capacity supply axis)
    (surgery : ∀ axis, SurgeryResources.profile.capacity axis ≤
      MachineContract.capacity supply axis) :
    MachineContract.check Input.timing env supply (n + 82) (sourceOps 0)
      (VerifiedResources.factoryDemand []) = true :=
  PreparationSurgeryResources.source_admission 0 supply (n + 82) room preparation surgery

theorem full_patch_peak : (saved 702).memoryAfter.peak = 784 := peak 702
theorem three_patch_peak : (saved 2160).memoryAfter.peak = 2242 := peak 2160

#verify_clean preparation_footprint
#verify_clean surgery_footprint
#verify_clean physical_footprint
#verify_clean source_traffic
#verify_clean split_inputs
#verify_clean input_order
#verify_clean output_order
#verify_clean apart
#verify_clean returns
#verify_clean records
#verify_clean classical_records
#verify_clean peak
#verify_clean machine
#verify_clean full_patch_peak
#verify_clean three_patch_peak
end FormalRV.Examples.GE2021Readout.ResidentSurgery
