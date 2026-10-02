import FormalRV.Examples.GE2021Readout.ActivePrefixCertificate

/-! Record identities cross the active prefix boundary, not just their count. The invariant
is extracted from the saved canonical run and structural traffic bounds, without replaying
the 27 extraction rounds. -/
namespace FormalRV.Examples.GE2021Readout.ActivePrefixHistory
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 400000
set_option Elab.async false

def Below (limit : Nat) (key : Protocol.RecordKey) : Prop :=
  key.1 ≠ .syndrome ∨ key.2 < limit

theorem repeated_traffic (n : Nat) : ∀ op ∈ Repetition.operations n,
    ∀ key ∈ ProtocolFraming.traffic program.env op,
      key.1 = .syndrome ∧ key.2 < 728*n := by
  intro op member key touched
  obtain ⟨i, index, loopMember⟩ := List.mem_flatMap.mp member
  obtain ⟨relocated, bodyMember, rfl⟩ := List.mem_map.mp loopMember
  obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp bodyMember
  change key ∈ ProtocolFraming.traffic program.env
    (RegisterOffset.operation program.env (Repetition.quantum i) (Repetition.classical i)
      original) at touched
  rw [Repetition.traffic_image] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  have bounded := Repetition.local_traffic original leafMember old used
  have earlier := List.mem_range.mp index
  refine ⟨ExtractionFrame.leaf_traffic original leafMember old used, ?_⟩
  change old.2 + 728*i < 728*n
  omega

theorem extraction_traffic (n data ancilla syndrome epoch : Nat) :
    ∀ op ∈ ExtractionFrame.operations n data ancilla syndrome epoch,
      ∀ key ∈ ProtocolFraming.traffic program.env op, Below (syndrome+728*n) key := by
  intro op member key touched
  obtain ⟨relocated, bodyMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
  have image := RegisterOffset.image program.env (LeafTemplate.qDelta data ancilla)
    (LeafTemplate.cDelta syndrome) original
  change key ∈ ProtocolFraming.traffic program.env (RegisterOffset.operation program.env
    (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) original) at touched
  simp only [ProtocolFraming.traffic, image.reads, image.writes, ← List.map_append] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  have bound := (repeated_traffic n original originalMember old used).2
  right
  change old.2 + syndrome < syndrome+728*n
  omega

theorem prefix_traffic : ∀ op ∈ ActivePrefixCertificate.operations,
    ∀ key ∈ ProtocolFraming.traffic program.env op, Below 19656 key := by
  intro op member key touched
  rcases List.mem_append.mp member with prepared | active
  · left
    have tag := ResidentSurgery.source_traffic 0 op prepared key touched
    rw [tag]
    decide
  · have checked : ∀ item ∈ NormalizedExecution.operations program.env
        (ActiveExtractionSource.operations ActivePrefixCertificate.globals [] 0),
        ∀ k ∈ ProtocolFraming.traffic program.env item, Below 19656 k := by
      rw [ActivePrefixCertificate.active_coordinates]
      exact extraction_traffic 27 0 55 0 267840
    exact ExecutionFootprints.traffic_of_normalized checked op active key touched

/-- Applies to every successful execution of the exact source prefix, including opaque ones. -/
theorem records {memory : Lifetimes.Ledger} {bound : Nat}
    (saved : ExecutionComposition.Certificate Input.timing program.env
      ActivePrefixCertificate.operations memory (Protocol.initial []) bound) :
    ∀ record ∈ saved.protocolAfter.records, Below 19656 record.key := by
  apply ExecutionFootprints.record_invariant (predicate := Below 19656) saved.protocol
  · simp [Protocol.initial]
  · intro op member key written
    exact prefix_traffic op member key (List.mem_append_right _ written)

#verify_clean repeated_traffic
#verify_clean extraction_traffic
#verify_clean prefix_traffic
#verify_clean records
end FormalRV.Examples.GE2021Readout.ActivePrefixHistory
