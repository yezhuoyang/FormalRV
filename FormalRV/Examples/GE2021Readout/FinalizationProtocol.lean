import FormalRV.Examples.GE2021Readout.FinalizationSource
import FormalRV.Examples.GE2021Readout.MaintenanceRecordInterface
import FormalRV.QParamSpecSys.Execution.ProtocolBandValidity

/-! Close the actual pending readout records, emit the final classical result, and preserve
completion through both releases. The precondition comes from the saved canonical chain. -/
namespace FormalRV.Examples.GE2021Readout.FinalizationProtocol
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open FinalizationSource ProtocolRecordBoundary
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

theorem decoder_reads : Protocol.recordKeys program.env decoder.reads =
    PrefixRecordInterface.syndrome := by
  simp [decoder, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, PrefixRecordInterface.syndrome]

theorem surgery_reads : Protocol.recordKeys program.env surgeryDecoder.reads =
    PrefixRecordInterface.classical := by
  simp [surgeryDecoder, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, PrefixRecordInterface.classical]

theorem classical_bound {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) :
    ∀ record ∈ before.records, record.key.1 = .c → record.key.2 < 54 := by
  have callTraffic (patch offset : Nat) : ∀ op ∈ ActiveMaintenanceChain.callOps patch offset,
      ∀ key ∈ ProtocolFraming.traffic program.env op, key.1 = .syndrome := by
    apply ExecutionFootprints.traffic_of_normalized
    rw [ActiveMaintenanceChain.normalized]
    intro op member key touched
    exact (MaintenanceCall.traffic _ _ _ _ _ op member key touched).1
  apply ExecutionFootprints.record_invariant (predicate := fun key ↦ key.1 = .c → key.2 < 54)
    ran (by simp [Protocol.initial])
  intro op member key written tag
  have touched := List.mem_append_right (Protocol.recordKeys program.env op.reads) written
  rcases List.mem_append.mp member with firstTwo | third
  · rcases List.mem_append.mp firstTwo with first | second
    · rcases PrefixRecordInterface.traffic op first key touched with ⟨_, upper⟩ | ⟨other, _⟩
      · exact upper
      · exact CReg.noConfusion (tag.symm.trans other)
    · have other := callTraffic 1 0 op second key touched
      exact CReg.noConfusion (tag.symm.trans other)
  · have other := callTraffic 2 9660600 op third key touched
    exact CReg.noConfusion (tag.symm.trans other)

def decoded (before : Protocol.State) := Protocol.advance Input.timing program.env before decoder
def surgeryDecoded (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (decoded before) surgeryDecoder
def measured (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (surgeryDecoded before) measurement
def released (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (measured before) releaseMany
def final (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (released before) releaseOne

theorem decoder_kind : Decoder program.env decoder := by
  change 0 < 27 ∧ 0 < 102375
  decide

theorem surgery_kind : Decoder program.env surgeryDecoder := by
  change 0 < 27
  decide

theorem decoder_step {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) :
    Protocol.step Input.timing program.env before decoder = some (decoded before) := by
  apply decode_step Input.timing program.env before decoder decoder_kind
    (ProtocolBandValidity.single program.env _ (by decide))
  · rw [decoder_reads]; simp [PrefixRecordInterface.syndrome]
  · rfl
  · rw [decoder_reads]
    intro key member
    exact MaintenanceRecordInterface.available ran (List.mem_append_right _ member)
  · exact (MaintenanceRecordInterface.ready ran).1
  · exact (MaintenanceRecordInterface.ready ran).2

theorem decoded_complete {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) : Protocol.complete (decoded before) = true := by
  apply decode_complete Input.timing program.env before decoder decoder_kind
  rw [decoder_reads]
  exact MaintenanceRecordInterface.covered ran

theorem surgery_step {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) :
    Protocol.step Input.timing program.env (decoded before) surgeryDecoder =
      some (surgeryDecoded before) := by
  apply decode_step Input.timing program.env (decoded before) surgeryDecoder surgery_kind
    (ProtocolBandValidity.single program.env _ (by decide))
  · rw [surgery_reads]; simp [PrefixRecordInterface.classical]
  · rfl
  · rw [surgery_reads, decoded, decode_keys _ _ _ _ decoder_kind]
    intro key member
    exact MaintenanceRecordInterface.available ran (List.mem_append_left _ member)
  · exact (advance_deadline Input.timing program.env before decoder 29256015
      (fun r h ↦ ((MaintenanceRecordInterface.ready ran).1 r h).trans (by decide))
      (by decide +kernel)).1
  · change 29141640 ≤ 29256015
    decide

theorem surgery_complete {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) : Protocol.complete (surgeryDecoded before) = true :=
  decode_complete Input.timing program.env (decoded before) surgeryDecoder surgery_kind
    (fun r h ↦ Or.inl ((complete_iff _).mp (decoded_complete ran) r h))

theorem measurement_step {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) :
    Protocol.step Input.timing program.env (surgeryDecoded before) measurement =
      some (measured before) := by
  have keys : (surgeryDecoded before).records.map Protocol.Record.key =
      before.records.map Protocol.Record.key := by
    rw [surgeryDecoded, decode_keys _ _ _ _ surgery_kind, decoded,
      decode_keys _ _ _ _ decoder_kind]
  have fresh : (surgeryDecoded before).records.any
      (fun r ↦ r.key == (CReg.c, 196938)) = false := by
    apply List.any_eq_false.mpr
    intro record member
    have old : record.key ∈ (surgeryDecoded before).records.map Protocol.Record.key :=
      List.mem_map.mpr ⟨record, member, rfl⟩
    rw [keys] at old
    obtain ⟨prior, present, same⟩ := List.mem_map.mp old
    simp only [beq_iff_eq]
    intro equal
    have key := same.trans equal
    have upper := classical_bound ran prior present (congrArg Prod.fst key)
    have index := congrArg Prod.snd key
    simp only at index
    omega
  have clock : (surgeryDecoded before).lastStart = 29256015 := rfl
  have valid : Protocol.validStep program.env (surgeryDecoded before) measurement = true := by
    simp [Protocol.validStep, Protocol.routeOK, Protocol.recordsOK, measurement, SurgeryLeaf.op,
      SurgeryLeaf.anc, Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys,
      RecordBand.lenOf, nexpr_eval, Lifetimes.keysOf, Lifetimes.siteKeys,
      siteKeysAt, fresh, clock, Time.toNs]
  simp only [Protocol.step, valid, ↓reduceIte]
  rfl

theorem release_steps (before : Protocol.State) :
    Protocol.step Input.timing program.env (measured before) releaseMany = some (released before) ∧
      Protocol.step Input.timing program.env (released before) releaseOne = some (final before) := by
  constructor <;>
    simp [Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      releaseMany, releaseOne, SurgeryLeaf.op, Protocol.bandsValid, Protocol.recordKeys,
      measured, released, final, Protocol.advance, measurement, Time.toNs,
      nexpr_eval]

theorem run {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) :
    Protocol.run Input.timing program.env physical before = some (final before) := by
  simp only [physical, Protocol.run, decoder_step ran, surgery_step ran, measurement_step ran,
    (release_steps before).1, (release_steps before).2, Option.bind_some]

theorem complete {before : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some before) : Protocol.complete (final before) = true := by
  have old := surgery_complete ran
  simpa [final, released, measured, Protocol.complete, Protocol.advance, releaseOne,
    releaseMany, measurement, SurgeryLeaf.op, Protocol.recordKeys, Protocol.bandKeys,
    RecordBand.lenOf, nexpr_eval, List.all_append] using old

#verify_clean decoder_reads
#verify_clean surgery_reads
#verify_clean classical_bound
#verify_clean decoder_kind
#verify_clean surgery_kind
#verify_clean decoder_step
#verify_clean decoded_complete
#verify_clean surgery_step
#verify_clean surgery_complete
#verify_clean measurement_step
#verify_clean release_steps
#verify_clean run
#verify_clean complete
end FormalRV.Examples.GE2021Readout.FinalizationProtocol
