import FormalRV.Examples.GE2021Readout.CallerDecodeAdmission

/-! Bound classical output identities through the actual caller trace. The proof uses
instruction footprints and the canonical record invariant, not a replay of its records. -/
namespace FormalRV.Examples.GE2021Readout.CallerRecordBounds
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open CallerFinalizationGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem prefix_bound (i : Nat) (legal : i < 3) :
    ∀ op ∈ CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i), ∀ key ∈ ProtocolFraming.traffic program.env op,
      key.1 = .c → key.2 < output i := by
  apply ExecutionFootprints.traffic_of_normalized
  rw [CallerPrefixNormalization.normalized Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) (ReadoutLower.root_iteration_scope i)]
  intro op member key touched tag
  obtain ⟨moved, movedMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp movedMember
  let values := CallerPrefixInstances.values i
  have image := RegisterOffset.image program.env (CallerPrefixNormalization.quantum values)
    (CallerPrefixNormalization.records values) original
  change key ∈ ProtocolFraming.traffic program.env
    (RegisterOffset.operation program.env (CallerPrefixNormalization.quantum values)
      (CallerPrefixNormalization.records values) original) at touched
  simp only [ProtocolFraming.traffic, image.reads, image.writes, ← List.map_append] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  change old.1 = .c at tag
  rcases CallerPrefixExecution.traffic original originalMember old used with
    ⟨_, bound⟩ | ⟨syndrome, _⟩
  · change old.2 + CallerPrefixNormalization.records values old.1 < _
    simp only [tag, CallerPrefixNormalization.records, CallerPrefixNormalization.classical]
    rw [(CallerPrefixInstances.coordinates i legal).2.2.1]
    unfold output CallerMaintenanceGeometry.syndrome
    omega
  · exact CReg.noConfusion (tag.symm.trans syndrome)

theorem maintenance (i : Nat) (legal : i < 3) :
    ∀ op ∈ CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i), ∀ key ∈ ProtocolFraming.traffic program.env op,
      key.1 = .syndrome := by
  have child (patch slot : Nat) :
      ∀ op ∈ CallerMaintenanceGeometry.callOps i patch slot,
      ∀ key ∈ ProtocolFraming.traffic program.env op, key.1 = .syndrome := by
    apply ExecutionFootprints.traffic_of_normalized
    rw [CallerMaintenanceGeometry.normalized]
    intro op member key touched
    exact (MaintenanceCall.traffic _ _ _ _ _ op member key touched).1
  rw [CallerMaintenanceGeometry.source_pair i legal]
  intro op member key touched
  exact (List.mem_append.mp member).elim
    (fun member ↦ child _ _ op member key touched)
    (fun member ↦ child _ _ op member key touched)

theorem preserved (i : Nat) (legal : i < 3) {before after : Protocol.State}
    (ran : Protocol.run Input.timing program.env (CallerMaintenanceChain.operations i)
      before = some after)
    (bounded : ∀ record ∈ before.records, record.key.1 = .c → record.key.2 < output i) :
    ∀ record ∈ after.records, record.key.1 = .c → record.key.2 < output i := by
  apply ExecutionFootprints.record_invariant
    (predicate := fun key ↦ key.1 = .c → key.2 < output i) ran bounded
  intro op member key written tag
  have touched := List.mem_append_right (Protocol.recordKeys program.env op.reads) written
  rcases List.mem_append.mp member with first | second
  · exact prefix_bound i legal op first key touched tag
  · exact CReg.noConfusion (tag.symm.trans (maintenance i legal op second key touched))

#verify_clean prefix_bound
#verify_clean maintenance
#verify_clean preserved
end FormalRV.Examples.GE2021Readout.CallerRecordBounds
