import FormalRV.Examples.GE2021Readout.MaintenanceRecordInterface

/-! Reuse the resident maintenance interface with a relocated caller ancilla block.
The saved partition and batch execution are transported; the child implementation stays opaque. -/
namespace FormalRV.Examples.GE2021Readout.ResidentMaintenanceAt
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def mapping (base : Nat) := RegisterOffset.frameRenaming
  (LeafTemplate.qDelta 0 base) (fun _ ↦ 0)
def foreign (left right base : Nat) :=
  (ResidentMaintenance.foreign left right).map (mapping base).qubit
def ports (left right base : Nat) :=
  (ResidentMaintenance.ports left right).map (mapping base).qubit

theorem count (left right base : Nat) : (foreign left right base).length+1358 =
    left+right+1413 := by
  rw [foreign, List.length_map]
  exact ResidentMaintenance.count left right

theorem partition (left right base : Nat) : (ports left right base).Perm
    (foreign left right base ++ MaintenanceIterations.inputs left) := by
  have fixed : (MaintenanceIterations.inputs left).map (mapping base).qubit =
      MaintenanceIterations.inputs left := by
    simp [MaintenanceIterations.inputs, mapping, RegisterOffset.frameRenaming,
      IdentityTransport.Renaming.ofIndices, LeafTemplate.qDelta, List.map_map, Function.comp_def]
  simpa only [ports, foreign, List.map_append, fixed] using
    (ResidentMaintenance.partition left right).map (mapping base).qubit

theorem away (left right base ancilla : Nat) (fresh : base+55 ≤ ancilla) :
    ∀ lease ∈ (initial (foreign left right base)).live,
      ExtractionFrame.outside left ancilla lease := by
  intro lease member
  obtain ⟨key, mapped, rfl⟩ := List.mem_map.mp member
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp mapped
  have saved := ResidentMaintenance.away left right (ancilla-base) (by omega)
    ⟨old, 0⟩ (List.mem_map.mpr ⟨old, present, rfl⟩)
  refine ⟨?_, ?_⟩
  · intro kind
    change old.1 = .data at kind
    have prior := saved.1 kind
    simpa [mapping, RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
      LeafTemplate.qDelta, kind] using prior
  · intro kind
    have prior := saved.2 kind
    change old.2 < ancilla-base at prior
    change old.2 + LeafTemplate.qDelta 0 base old.1 < ancilla
    change old.1 = .anc at kind
    simp only [kind, LeafTemplate.qDelta]
    omega

/-- Pending caller records survive exactly; every record added by maintenance is closed. -/
theorem enter (n left right base ancilla syndrome epoch : Nat) (positive : 0 < n)
    (fresh : base+55 ≤ ancilla) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (ports left right base) epoch (left+right+1413)
      memory history)
    (older : ∀ record ∈ history.records, Below syndrome record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ epoch) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceIterations.operations n left ancilla syndrome epoch) memory history
        (left+right+1413),
      ReadyPortExecution.Boundary (ports left right base) (1073400*n+epoch) (left+right+1413)
        result.memoryAfter result.protocolAfter ∧
      ProtocolRecordBoundary.Extension history result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+2184*n ∧
      (∀ record ∈ result.protocolAfter.records, Below (syndrome+2184*n) record.key) ∧
      (∀ record ∈ result.protocolAfter.records, record.readyAt ≤ 1073400*n+epoch) := by
  have entry : ReadyPortExecution.Boundary (ports left right base) epoch
      ((foreign left right base).length+1358) memory history := by rwa [count]
  have called := MaintenanceCall.enter n left ancilla syndrome epoch positive
    (foreign left right base) (ports left right base) memory history entry
    (partition left right base) (away left right base ancilla fresh) older
  rw [count] at called
  obtain ⟨result, returned, size, bounded, _, _⟩ := called
  obtain ⟨extended, _, deadline, _⟩ := MaintenanceRecordInterface.maintenance
    n left ancilla syndrome epoch positive result.protocol older ready before.ready.protocolClock
  exact ⟨result, returned, extended, size, bounded, deadline⟩

#verify_clean count
#verify_clean partition
#verify_clean away
#verify_clean enter
end FormalRV.Examples.GE2021Readout.ResidentMaintenanceAt
