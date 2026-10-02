import FormalRV.Examples.GE2021Readout.CallerPrefixNormalization
import FormalRV.Examples.GE2021Readout.PrefixRecordInterface

/-! Execute the compiled prefix at arbitrary caller addresses and times, retaining all
surrounding data and prior records. The caller does not reprove extraction or surgery.
Whole-source SSA and final decoding remain separate obligations. -/
namespace FormalRV.Examples.GE2021Readout.CallerPrefixExecution
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource Lifetimes
open CallerPrefixNormalization
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

noncomputable def raw := (ActivePrefixCertificate.certified 0 Input.supply
  (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)).2.choose

noncomputable def saved : ExecutionComposition.Certificate Input.timing program.env physical
    (initial (ResidentSurgery.inputs 702)) (Protocol.initial []) 1413 where
  memoryAfter := raw.memoryAfter
  protocolAfter := raw.protocolAfter
  lifetime := by rw [← saved_normalized, NormalizedExecution.memory_run]; exact raw.lifetime
  protocol := by rw [← saved_normalized, NormalizedExecution.protocol_run]; exact raw.protocol
  peakBound := raw.peakBound

theorem returns : ReadyPortExecution.Boundary (ResidentSurgery.outputs 702) 9820440 1413
    saved.memoryAfter saved.protocolAfter :=
  (ActivePrefixCertificate.certified 0 Input.supply
    (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)).2.choose_spec.1

theorem count : saved.protocolAfter.records.length = 19710 :=
  PrefixRecordInterface.count raw.protocol

theorem record_keys : (saved.protocolAfter.records.map Protocol.Record.key).Perm
    PrefixRecordInterface.keys := PrefixRecordInterface.exact_keys raw.protocol

def mapping (values : String → Nat) :=
  RegisterOffset.frameRenaming (quantum values) (records values)

def inputs (values : String → Nat) := (ResidentSurgery.inputs 702).map (mapping values).qubit
def outputs (values : String → Nat) := (ResidentSurgery.outputs 702).map (mapping values).qubit

theorem footprint : ∀ op ∈ physical, ∀ key ∈ LifetimeFrame.touched program.env op,
    ExtractionFrame.within key := by
  have widen {key : Key} (covered : ResidentSurgery.within key) : ExtractionFrame.within key := by
    rcases covered with ancilla | ⟨data, bound⟩
    · exact Or.inr ancilla
    · exact Or.inl ⟨data, by omega⟩
  intro op member key touched
  rcases List.mem_append.mp member with preparation | rest
  · exact widen (ResidentSurgery.preparation_footprint op preparation key touched)
  · rcases List.mem_append.mp rest with surgery | extraction
    · obtain ⟨shifted, loopMember, rfl⟩ := List.mem_map.mp surgery
      obtain ⟨round, _, bodyMember⟩ := List.mem_flatMap.mp loopMember
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
      exact widen (ResidentSurgery.surgery_footprint round original originalMember key touched)
    · obtain ⟨moved, bodyMember, rfl⟩ := List.mem_map.mp extraction
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
      change key ∈ LifetimeFrame.touched program.env
        (RegisterOffset.operation program.env (LeafTemplate.qDelta 0 55)
          (LeafTemplate.cDelta 0) original) at touched
      rw [ExecutionFootprints.touched_image (RegisterOffset.image _ _ _ original)] at touched
      obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
      rcases ExtractionFrame.repeated_footprint 27 original originalMember old used with
        ⟨tag, bound⟩ | tag
      · left
        simpa [RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
          LeafTemplate.qDelta, tag] using bound
      · exact Or.inr tag

/-- Only the active patch is borrowed. All other resident data remain allocated and untouched. -/
theorem separate (values : String → Nat) (foreign : List Key)
    (outside : ∀ key ∈ foreign, key.1 = .data ∧
      (key.2 < CallerSurgery.data values ∨ CallerSurgery.data values + 729 ≤ key.2)) :
    LifetimeFraming.apart program.env (initial foreign).live (relocated values) := by
  intro op member key touched occupied
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  rw [ExecutionFootprints.touched_image (RegisterOffset.image _ _ _ original)] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  simp only [initial, List.map_map, Function.comp_def, List.map_id'] at occupied
  have resident := outside _ occupied
  rcases footprint original originalMember old used with ⟨tag, bound⟩ | tag
  · have away := resident.2
    change _ + LeafTemplate.qDelta _ _ old.1 < _ ∨ _ ≤
      _ + LeafTemplate.qDelta _ _ old.1 at away
    simp only [tag, LeafTemplate.qDelta] at away
    omega
  · have kinds := resident.1
    change old.1 = .data at kinds
    rw [tag] at kinds
    contradiction

theorem traffic : ∀ op ∈ physical, ∀ key ∈ ProtocolFraming.traffic program.env op,
    PrefixRecordInterface.Classical key ∨ PrefixRecordInterface.Syndrome key := by
  rw [← saved_normalized]
  intro op member key touched
  obtain ⟨operand, operandMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp operandMember
  rw [ExecutionFootprints.traffic_normalized] at touched
  exact PrefixRecordInterface.traffic original originalMember key touched

/-- The caller need only separate two compact record intervals from its retained history. -/
def Fresh (values : String → Nat) (history : Protocol.State) : Prop :=
  ∀ record ∈ history.records,
    (record.key.1 = .c → record.key.2 < CallerSurgery.record values ∨
      CallerSurgery.record values + 54 ≤ record.key.2) ∧
    (record.key.1 = .syndrome → record.key.2 < ActiveExtractionSource.syndrome values ∨
      ActiveExtractionSource.syndrome values + 19656 ≤ record.key.2)

theorem history_separate (values : String → Nat) (history : Protocol.State)
    (fresh : Fresh values history) : ∀ op ∈ relocated values,
      ProtocolHistory.RecordsSeparate program.env history op := by
  intro op member record present touched
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  have image := RegisterOffset.image program.env (quantum values) (records values) original
  simp only [ProtocolFraming.traffic, image.reads, image.writes, ← List.map_append] at touched
  obtain ⟨old, used, equal⟩ := List.mem_map.mp touched
  have tag := congrArg Prod.fst equal
  have index := congrArg Prod.snd equal
  change old.1 = record.key.1 at tag
  change old.2 + records values old.1 = record.key.2 at index
  rcases traffic original originalMember old used with ⟨kind, bound⟩ | ⟨kind, bound⟩
  · have apart := (fresh record present).1 (tag.symm.trans kind)
    simp only [kind, records, classical] at index
    omega
  · have apart := (fresh record present).2 (tag.symm.trans kind)
    simp only [kind, records, classical] at index
    omega

theorem enter (globals locals : Bindings) (epoch : Nat) (foreign : List Key)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals))
    (outside : ∀ key ∈ foreign, key.1 = .data ∧
      (key.2 < CallerSurgery.data (envOf (locals ++ globals)) ∨
        CallerSurgery.data (envOf (locals ++ globals)) + 729 ≤ key.2))
    {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary
      (foreign ++ inputs (envOf (locals ++ globals))) epoch (foreign.length+1413) memory history)
    (fresh : Fresh (envOf (locals ++ globals)) history) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (operations globals locals epoch) memory history (foreign.length+1413),
      ReadyPortExecution.Boundary (foreign ++ outputs (envOf (locals ++ globals)))
        (9820440+epoch) (foreign.length+1413) result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+19710 ∧
      ∃ newRecords, result.protocolAfter.records = history.records ++ newRecords ∧
        (newRecords.map Protocol.Record.key).Perm
          (PrefixRecordInterface.keys.map (mapping (envOf (locals ++ globals))).classical) := by
  let values := envOf (locals ++ globals)
  have nonempty : relocated values ≠ [] := by
    simp [relocated, physical, PreparationSource.localOps]
  obtain ⟨result, ready, exactRecords, _⟩ := ReadyCallTransport.enter (mapping values)
    (RegisterOffset.images program.env (quantum values) (records values) physical)
    saved returns nonempty foreign epoch (normalized globals locals epoch supplied)
    (separate values foreign outside) before (history_separate values history fresh)
  refine ⟨result, ready, ?_, _, exactRecords, ?_⟩
  · rw [exactRecords]
    simp only [List.length_append, ClockTranslation.protocol, IdentityTransport.protocol,
      List.length_map, count]
  · simpa only [ClockTranslation.protocol, ClockTranslation.record, IdentityTransport.protocol,
      IdentityTransport.record, List.map_map, Function.comp_def] using
      record_keys.map (mapping values).classical

#verify_clean saved
#verify_clean returns
#verify_clean count
#verify_clean record_keys
#verify_clean footprint
#verify_clean separate
#verify_clean traffic
#verify_clean history_separate
#verify_clean enter
end FormalRV.Examples.GE2021Readout.CallerPrefixExecution
