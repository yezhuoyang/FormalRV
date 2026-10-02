import FormalRV.Examples.GE2021Readout.CallerClosedIteration

/-! The compact record invariant at successive outer-loop entries. Low caller records
advance with the active patch; maintenance and final outputs occupy a separate high region. -/
namespace FormalRV.Examples.GE2021Readout.CallerLoopRecords
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open CallerMaintenanceGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def Good (i : Nat) (key : Protocol.RecordKey) : Prop :=
  key.2 < syndrome i 0 ∧
    (key.1 = .c → key.2 < 54*i ∨ 197100 ≤ key.2) ∧
    (key.1 = .syndrome → key.2 < 59130+19656*i ∨ 197100 ≤ key.2)

theorem monotone (i : Nat) (key : Protocol.RecordKey) (saved : Good i key) :
    Good (i+1) key := by
  refine ⟨?_, ?_, ?_⟩
  · have bound := saved.1
    unfold syndrome at *
    omega
  · intro tag
    have prior := saved.2.1 tag
    omega
  · intro tag
    have prior := saved.2.2 tag
    omega

theorem fresh (i : Nat) (legal : i < 3) {history : Protocol.State}
    (good : ∀ record ∈ history.records, Good i record.key) :
    CallerPrefixExecution.Fresh (CallerPrefixInstances.values i) history := by
  intro record member
  have saved := good record member
  rw [(CallerPrefixInstances.coordinates i legal).2.2.1,
    (CallerPrefixInstances.coordinates i legal).2.2.2]
  constructor
  · intro tag
    have prior := saved.2.1 tag
    omega
  · intro tag
    have prior := saved.2.2 tag
    omega

theorem prefix_ports (i : Nat) :
    ∀ op ∈ CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i), ∀ key ∈ ProtocolFraming.traffic program.env op,
      key ∈ CallerMaintenanceChain.keys i := by
  apply ExecutionFootprints.traffic_of_normalized
  rw [CallerPrefixNormalization.normalized Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) (ReadoutLower.root_iteration_scope i)]
  intro op member key touched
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
  apply List.mem_map.mpr
  refine ⟨old, ?_, rfl⟩
  rcases CallerPrefixExecution.traffic original originalMember old used with
    ⟨tag, bound⟩ | ⟨tag, bound⟩
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨old.2, List.mem_range.mpr bound, Prod.ext tag.symm rfl⟩
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨old.2, List.mem_range.mpr bound, Prod.ext tag.symm rfl⟩

theorem prefix_keys (i : Nat) (legal : i < 3) :
    ∀ key ∈ CallerMaintenanceChain.keys i, Good (i+1) key := by
  intro key member
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp present with classical | extracted
  all_goals
    obtain ⟨j, bound, rfl⟩ := List.mem_map.mp (by assumption)
    have small := List.mem_range.mp bound
    simp only [Good, syndrome, CallerPrefixExecution.mapping, RegisterOffset.frameRenaming,
      IdentityTransport.Renaming.ofIndices, CallerPrefixNormalization.records,
      CallerPrefixNormalization.classical, (CallerPrefixInstances.coordinates i legal).2.2.1,
      (CallerPrefixInstances.coordinates i legal).2.2.2]
    simp only [reduceCtorEq, true_implies, false_implies, and_true, true_and]
    omega

theorem maintenance_keys (i : Nat) (legal : i < 3) :
    ∀ op ∈ CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i), ∀ key ∈ ProtocolFraming.traffic program.env op,
      Good (i+1) key := by
  have child (patch slot : Nat) (within : patch < 3) :
      ∀ op ∈ callOps i patch slot, ∀ key ∈ ProtocolFraming.traffic program.env op,
        Good (i+1) key := by
    apply ExecutionFootprints.traffic_of_normalized
    rw [normalized]
    intro op member key touched
    have bounds := MaintenanceCall.traffic _ _ _ _ _ op member key touched
    change key.1 = .syndrome ∧ syndrome i patch ≤ key.2 ∧
      key.2 < syndrome i patch+2184*9 at bounds
    unfold Good syndrome at *
    omega
  rw [source_pair i legal]
  intro op member key touched
  exact (List.mem_append.mp member).elim
    (fun member ↦ child _ _ (order i legal).1 op member key touched)
    (fun member ↦ child _ _ (order i legal).2.1 op member key touched)

theorem final_keys (i : Nat) (legal : i < 3) :
    ∀ op ∈ CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i), ∀ key ∈ ProtocolFraming.traffic program.env op,
      Good (i+1) key := by
  apply ExecutionFootprints.traffic_of_normalized
  rw [CallerFinalizationGeometry.normalized i legal]
  intro op member key touched
  simp only [CallerFinalizationGeometry.physical, List.mem_cons, List.mem_nil_iff, or_false]
    at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · apply prefix_keys i legal key
    rw [CallerDecodeAdmission.key_ports i legal]
    apply List.mem_append_right
    simpa only [ProtocolFraming.traffic, CallerFinalizationGeometry.decoder,
      SurgeryLeaf.op, Protocol.recordKeys, List.flatMap_nil, List.append_nil] using touched
  · apply prefix_keys i legal key
    rw [CallerDecodeAdmission.key_ports i legal]
    apply List.mem_append_left
    simpa only [ProtocolFraming.traffic, CallerFinalizationGeometry.surgery,
      SurgeryLeaf.op, Protocol.recordKeys, List.flatMap_nil, List.append_nil] using touched
  · have only : ProtocolFraming.traffic program.env (CallerFinalizationGeometry.measurement i) =
        [(CReg.c, CallerFinalizationGeometry.output i)] := by
      simp [ProtocolFraming.traffic, CallerFinalizationGeometry.measurement, SurgeryLeaf.op,
        Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf, nexpr_eval]
    rw [only, List.mem_singleton] at touched
    subst key
    unfold Good CallerFinalizationGeometry.output syndrome
    omega
  · simp [ProtocolFraming.traffic, CallerFinalizationGeometry.releaseMany,
      SurgeryLeaf.op, Protocol.recordKeys] at touched
  · simp [ProtocolFraming.traffic, CallerFinalizationGeometry.releaseOne,
      SurgeryLeaf.op, Protocol.recordKeys] at touched

theorem preserved (i : Nat) (legal : i < 3) {before after : Protocol.State}
    (ran : Protocol.run Input.timing program.env
      (ReadoutAssembly.iterationOps Input.program.witness (ReadoutServices.locals i)
        (ReadoutServices.epoch i)) before = some after)
    (good : ∀ record ∈ before.records, Good i record.key) :
    ∀ record ∈ after.records, Good (i+1) record.key := by
  apply ExecutionFootprints.record_invariant (predicate := Good (i+1)) ran
    (fun record member ↦ monotone i record.key (good record member))
  intro op member key written
  have touched := List.mem_append_right (Protocol.recordKeys program.env op.reads) written
  rw [CallerClosedIteration.source_pair i] at member
  rcases List.mem_append.mp member with main | final
  · rcases List.mem_append.mp main with first | second
    · exact prefix_keys i legal key (prefix_ports i op first key touched)
    · exact maintenance_keys i legal op second key touched
  · exact final_keys i legal op final key touched

#verify_clean monotone
#verify_clean fresh
#verify_clean prefix_ports
#verify_clean prefix_keys
#verify_clean maintenance_keys
#verify_clean final_keys
#verify_clean preserved
end FormalRV.Examples.GE2021Readout.CallerLoopRecords
