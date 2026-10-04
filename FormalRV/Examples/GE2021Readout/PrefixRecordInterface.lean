import FormalRV.Examples.GE2021Readout.ActivePrefixHistory
import FormalRV.QParamSpecSys.Decode.ProtocolRecordBoundary
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly

/-! Exact record ports of the saved preparation, surgery and extraction prefix. Uniqueness,
count and bounded identities determine the complete interface without enumerating a trace. -/
namespace FormalRV.Examples.GE2021Readout.PrefixRecordInterface
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def Classical (key : Protocol.RecordKey) : Prop := key.1 = .c ∧ key.2 < 54
def Syndrome (key : Protocol.RecordKey) : Prop := key.1 = .syndrome ∧ key.2 < 19656
def classical := (List.range 54).map (fun i ↦ (CReg.c, i))
def syndrome := (List.range 19656).map (fun i ↦ (CReg.syndrome, i))
def keys := classical ++ syndrome

theorem prepared_traffic : ∀ op ∈ PreparationSurgeryResources.sourceOps 0,
    ∀ key ∈ ProtocolFraming.traffic program.env op, Classical key := by
  apply ExecutionFootprints.traffic_of_normalized
  have normalized : NormalizedExecution.operations program.env
      (PreparationSurgeryResources.sourceOps 0) = PreparationSurgeryResources.physical 0 :=
    PreparationSurgeryResources.normalized 0
  rw [normalized]
  intro op member key touched
  rcases List.mem_append.mp member with prepared | surgery
  · obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp prepared
    change key ∈ ProtocolFraming.traffic program.env original at touched
    have empty : ProtocolFraming.traffic program.env original = [] :=
      PreparationExecution.no_traffic original localMember
    rw [empty] at touched
    contradiction
  · obtain ⟨shifted, loopMember, rfl⟩ := List.mem_map.mp surgery
    obtain ⟨round, index, roundMember⟩ := List.mem_flatMap.mp loopMember
    obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp roundMember
    obtain ⟨tag, bound⟩ := SurgeryIterations.traffic round original localMember key touched
    have small := List.mem_range.mp index
    exact ⟨tag, by omega⟩

theorem active_traffic : ∀ op ∈
    ActiveExtractionSource.operations ActivePrefixCertificate.globals [] 0,
    ∀ key ∈ ProtocolFraming.traffic program.env op, Syndrome key := by
  apply ExecutionFootprints.traffic_of_normalized
  rw [ActivePrefixCertificate.active_coordinates]
  intro op member key touched
  obtain ⟨relocated, bodyMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
  have image := RegisterOffset.image program.env (LeafTemplate.qDelta 0 55)
    (LeafTemplate.cDelta 0) original
  change key ∈ ProtocolFraming.traffic program.env (RegisterOffset.operation program.env
    (LeafTemplate.qDelta 0 55) (LeafTemplate.cDelta 0) original) at touched
  simp only [ProtocolFraming.traffic, image.reads, image.writes, ← List.map_append] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  have bound := ActivePrefixHistory.repeated_traffic 27 original originalMember old used
  exact bound

theorem traffic : ∀ op ∈ ActivePrefixCertificate.operations,
    ∀ key ∈ ProtocolFraming.traffic program.env op, Classical key ∨ Syndrome key := by
  intro op member key touched
  exact (List.mem_append.mp member).elim
    (fun h ↦ Or.inl (prepared_traffic op h key touched))
    (fun h ↦ Or.inr (active_traffic op h key touched))

theorem bounds {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActivePrefixCertificate.operations
      (Protocol.initial []) = some after) :
    ∀ record ∈ after.records, Classical record.key ∨ Syndrome record.key := by
  apply ExecutionFootprints.record_invariant (predicate := fun key ↦ Classical key ∨ Syndrome key)
    ran (by simp [Protocol.initial])
  intro op member key written
  exact traffic op member key (List.mem_append_right _ written)

theorem count {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActivePrefixCertificate.operations
      (Protocol.initial []) = some after) : after.records.length = 19710 := by
  obtain ⟨_, saved, _, records, _, _⟩ := ActivePrefixCertificate.certified 1458
    Input.supply (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)
  have same := Option.some.inj (ran.symm.trans saved.protocol)
  rw [same]
  exact records

theorem exact_keys {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActivePrefixCertificate.operations
      (Protocol.initial []) = some after) : (after.records.map Protocol.Record.key).Perm keys := by
  have unique := ProtocolSSA.run_unique ran (by simp [Protocol.initial])
  have included : after.records.map Protocol.Record.key ⊆ keys := by
    intro key member
    obtain ⟨record, present, rfl⟩ := List.mem_map.mp member
    rcases bounds ran record present with ⟨tag, upper⟩ | ⟨tag, upper⟩
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨record.key.2, List.mem_range.mpr upper, Prod.ext tag.symm rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨record.key.2, List.mem_range.mpr upper, Prod.ext tag.symm rfl⟩)
  exact (unique.subperm included).perm_of_length_le
    (by simp only [keys, classical, syndrome, List.length_append, List.length_map,
      List.length_range, count ran]; omega)

theorem covered {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActivePrefixCertificate.operations
      (Protocol.initial []) = some after) :
    ∀ record ∈ after.records, ProtocolRecordBoundary.Closed record ∨ record.key ∈ syndrome := by
  intro record member
  rcases bounds ran record member with ⟨tag, _⟩ | ⟨tag, upper⟩
  · exact Or.inl (Or.inl (by rw [tag]; decide))
  · exact Or.inr (List.mem_map.mpr
      ⟨record.key.2, List.mem_range.mpr upper, Prod.ext tag.symm rfl⟩)

theorem ready {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActivePrefixCertificate.operations
      (Protocol.initial []) = some after) :
    (∀ record ∈ after.records, record.readyAt ≤ 9820440) ∧ after.lastStart ≤ 9820440 :=
  ProtocolRecordBoundary.deadline ran (by simp [Protocol.initial]) (by decide)
    ActivePrefixCertificate.completion

#verify_clean prepared_traffic
#verify_clean active_traffic
#verify_clean traffic
#verify_clean bounds
#verify_clean count
#verify_clean exact_keys
#verify_clean covered
#verify_clean ready
end FormalRV.Examples.GE2021Readout.PrefixRecordInterface
