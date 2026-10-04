import FormalRV.Examples.GE2021Readout.CallerRecordBounds
import FormalRV.QParamSpecSys.Decode.ProtocolRecordClosure

/-! Finish the actual caller protocol from compact record postconditions. Both decoders,
the fresh final measurement and the two releases use the canonical protocol interpreter. -/
namespace FormalRV.Examples.GE2021Readout.CallerFinalizationProtocol
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open CallerFinalizationGeometry ProtocolRecordBoundary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def decoded (i : Nat) (before : Protocol.State) :=
  Protocol.advance Input.timing program.env before (decoder i)
def surgeryDecoded (i : Nat) (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (decoded i before) (surgery i)
def measured (i : Nat) (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (surgeryDecoded i before) (measurement i)
def released (i : Nat) (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (measured i before) (releaseMany i)
def final (i : Nat) (before : Protocol.State) :=
  Protocol.advance Input.timing program.env (released i before) (releaseOne i)

theorem surgery_kind (i : Nat) : Decoder program.env (surgery i) := by
  change 0 < 27
  decide

theorem surgery_step (i : Nat) (legal : i < 3) {entry before : Protocol.State}
    (returned : CallerDecodeAdmission.Returns i entry before)
    (ready : ∀ record ∈ before.records, record.readyAt ≤ CallerMaintenanceGeometry.finish i) :
    Protocol.step Input.timing program.env (decoded i before) (surgery i) =
      some (surgeryDecoded i before) := by
  apply decode_step Input.timing program.env (decoded i before) (surgery i) (surgery_kind i)
    (ProtocolBandValidity.single program.env _ (by change 0 < 54*i+53+1-54*i; omega))
  · intro empty
    have size : (Protocol.recordKeys program.env (surgery i).reads).length = 54 := by
      simp [surgery, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
        nexpr_eval]
      omega
    rw [empty] at size
    contradiction
  · rfl
  · rw [decoded, decode_keys _ _ _ _ (CallerDecodeAdmission.kind i)]
    intro key member
    apply CallerDecodeAdmission.available i returned
    rw [CallerDecodeAdmission.key_ports i legal]
    exact List.mem_append_left _ member
  · exact (advance_deadline Input.timing program.env before (decoder i)
      (CallerMaintenanceGeometry.finish i+114375)
      (fun record member ↦ (ready record member).trans (by omega))
      (by change CallerMaintenanceGeometry.finish i+114375 ≤
            CallerMaintenanceGeometry.finish i+114375
          exact Nat.le_refl _)).1
  · change CallerMaintenanceGeometry.finish i ≤ CallerMaintenanceGeometry.finish i+114375
    omega

theorem measurement_step (i : Nat) (before : Protocol.State)
    (bounded : ∀ record ∈ before.records, record.key.1 = .c → record.key.2 < output i) :
    Protocol.step Input.timing program.env (surgeryDecoded i before) (measurement i) =
      some (measured i before) := by
  have keys : (surgeryDecoded i before).records.map Protocol.Record.key =
      before.records.map Protocol.Record.key := by
    rw [surgeryDecoded, decode_keys _ _ _ _ (surgery_kind i), decoded,
      decode_keys _ _ _ _ (CallerDecodeAdmission.kind i)]
  have fresh : (surgeryDecoded i before).records.any
      (fun record ↦ record.key == (CReg.c, output i)) = false := by
    apply List.any_eq_false.mpr
    intro record member
    have old : record.key ∈ (surgeryDecoded i before).records.map Protocol.Record.key :=
      List.mem_map.mpr ⟨record, member, rfl⟩
    rw [keys] at old
    obtain ⟨prior, present, same⟩ := List.mem_map.mp old
    simp only [beq_iff_eq]
    intro equal
    have key := same.trans equal
    have upper := bounded prior present (congrArg Prod.fst key)
    have index := congrArg Prod.snd key
    simp only at index
    omega
  have clock : (surgeryDecoded i before).lastStart =
      CallerMaintenanceGeometry.finish i+114375 := rfl
  have valid : Protocol.validStep program.env (surgeryDecoded i before) (measurement i) = true := by
    simp [Protocol.validStep, Protocol.routeOK, Protocol.recordsOK, measurement, SurgeryLeaf.op,
      SurgeryLeaf.anc, Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys,
      RecordBand.lenOf, nexpr_eval, Lifetimes.keysOf, Lifetimes.siteKeys,
      siteKeysAt, fresh, clock, Time.toNs]
  simp only [Protocol.step, valid, ↓reduceIte]
  rfl

theorem release_steps (i : Nat) (before : Protocol.State) :
    Protocol.step Input.timing program.env (measured i before) (releaseMany i) =
        some (released i before) ∧
      Protocol.step Input.timing program.env (released i before) (releaseOne i) =
        some (final i before) := by
  constructor <;>
    simp [Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      releaseMany, releaseOne, SurgeryLeaf.op, Protocol.bandsValid, Protocol.recordKeys,
      measured, released, final, Protocol.advance, measurement, Time.toNs,
      nexpr_eval, endAt]

theorem cleanup_complete (i : Nat) (before : Protocol.State)
    (done : Protocol.complete (surgeryDecoded i before) = true) :
    Protocol.complete (final i before) = true := by
  apply ProtocolRecordClosure.advance _ _ _ (releaseOne i)
  · apply ProtocolRecordClosure.advance _ _ _ (releaseMany i)
    · exact ProtocolRecordClosure.advance _ _ _ (measurement i) done (by
        simp [measurement, SurgeryLeaf.op, Protocol.recordKeys, Protocol.bandKeys,
          RecordBand.lenOf, nexpr_eval])
    · simp [releaseMany, SurgeryLeaf.op, Protocol.recordKeys]
  · simp [releaseOne, SurgeryLeaf.op, Protocol.recordKeys]

theorem run (i : Nat) (legal : i < 3) {entry before : Protocol.State}
    (returned : CallerDecodeAdmission.Returns i entry before)
    (complete : Protocol.complete entry = true)
    (ready : ∀ record ∈ before.records, record.readyAt ≤ CallerMaintenanceGeometry.finish i)
    (clock : before.lastStart ≤ CallerMaintenanceGeometry.finish i)
    (bounded : ∀ record ∈ before.records, record.key.1 = .c → record.key.2 < output i) :
    Protocol.run Input.timing program.env (physical i) before = some (final i before) ∧
      Protocol.complete (final i before) = true := by
  have first := CallerDecodeAdmission.step i legal returned complete ready clock
  have firstStep : Protocol.step Input.timing program.env before (decoder i) =
      some (decoded i before) := first.1
  have secondComplete : Protocol.complete (surgeryDecoded i before) = true :=
    decode_complete Input.timing program.env (decoded i before) (surgery i) (surgery_kind i)
      (fun record member ↦ Or.inl ((complete_iff _).mp first.2 record member))
  constructor
  · exact ProtocolRecordClosure.cons firstStep
      (ProtocolRecordClosure.cons (surgery_step i legal returned ready)
        (ProtocolRecordClosure.cons (measurement_step i before bounded)
          (ProtocolRecordClosure.cons (release_steps i before).1
            (ProtocolRecordClosure.cons (release_steps i before).2 rfl))))
  · exact cleanup_complete i before secondComplete

#verify_clean surgery_kind
#verify_clean surgery_step
#verify_clean measurement_step
#verify_clean release_steps
#verify_clean cleanup_complete
#verify_clean run
end FormalRV.Examples.GE2021Readout.CallerFinalizationProtocol
