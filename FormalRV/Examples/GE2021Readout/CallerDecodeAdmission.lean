import FormalRV.Examples.GE2021Readout.CallerMaintenanceChain
import FormalRV.Examples.GE2021Readout.CallerFinalizationGeometry

/-! Discharge the actual final syndrome decoder from the composed caller record interface.
No measurement list is enumerated and no maintenance execution is repeated. -/
namespace FormalRV.Examples.GE2021Readout.CallerDecodeAdmission
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open CallerFinalizationGeometry ProtocolRecordBoundary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem key_ports (i : Nat) (legal : i < 3) : CallerMaintenanceChain.keys i =
    Protocol.recordKeys program.env (surgery i).reads ++
      Protocol.recordKeys program.env (decoder i).reads := by
  have length (base last : Nat) : base+last+1-base = last+1 := by omega
  simp only [CallerMaintenanceChain.keys, PrefixRecordInterface.keys,
    PrefixRecordInterface.classical, PrefixRecordInterface.syndrome, List.map_append,
    List.map_map, Function.comp_def, CallerPrefixExecution.mapping,
    RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
    CallerPrefixNormalization.records, CallerPrefixNormalization.classical,
    (CallerPrefixInstances.coordinates i legal).2.2.1,
    (CallerPrefixInstances.coordinates i legal).2.2.2,
    surgery, decoder, Protocol.recordKeys, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Protocol.bandKeys, RecordBand.lenOf, nexpr_eval, length]
  simp only [Nat.add_comm]

def Returns (i : Nat) (before after : Protocol.State) : Prop :=
  ∃ pending closed, after.records = before.records ++ pending ++ closed ∧
    (pending.map Protocol.Record.key).Perm (CallerMaintenanceChain.keys i) ∧
    ∀ record ∈ closed, Closed record

theorem available (i : Nat) {before after : Protocol.State} (returned : Returns i before after) :
    CallerMaintenanceChain.keys i ⊆ after.records.map Protocol.Record.key := by
  obtain ⟨pending, closed, records, keys, _⟩ := returned
  rw [records, List.map_append, List.map_append]
  intro key member
  exact List.mem_append_left _ (List.mem_append_right _ (keys.mem_iff.mpr member))

theorem covered (i : Nat) (legal : i < 3) {before after : Protocol.State}
    (returned : Returns i before after) (complete : Protocol.complete before = true) :
    ∀ record ∈ after.records, Closed record ∨
      record.key ∈ Protocol.recordKeys program.env (decoder i).reads := by
  obtain ⟨pending, closed, records, keys, closedRecords⟩ := returned
  intro record member
  rw [records] at member
  rcases List.mem_append.mp member with oldOrPending | newClosed
  · rcases List.mem_append.mp oldOrPending with old | added
    · exact Or.inl ((complete_iff before).mp complete record old)
    · have present := keys.mem_iff.mp (List.mem_map.mpr ⟨record, added, rfl⟩)
      rw [key_ports i legal] at present
      rcases List.mem_append.mp present with classical | syndrome
      · left
        have tag : record.key.1 = .c := by
          obtain ⟨band, member, keyMember⟩ := List.mem_flatMap.mp classical
          have same : band = ⟨.lit (54*i), .lit (54*i+53), .c⟩ := by
            simpa only [surgery, List.mem_singleton] using member
          subst band
          obtain ⟨j, _, equal⟩ := List.mem_map.mp keyMember
          exact (congrArg Prod.fst equal).symm
        exact Or.inl (by rw [tag]; decide)
      · exact Or.inr syndrome
  · exact Or.inl (closedRecords record newClosed)

theorem kind (i : Nat) : Decoder program.env (decoder i) := by
  change 0 < 27 ∧ 0 < 102375
  decide

/-- The large decoder needs only its record ports, readiness and prior-history closure. -/
theorem step (i : Nat) (legal : i < 3) {before after : Protocol.State}
    (returned : Returns i before after) (complete : Protocol.complete before = true)
    (ready : ∀ record ∈ after.records, record.readyAt ≤ CallerMaintenanceGeometry.finish i)
    (clock : after.lastStart ≤ CallerMaintenanceGeometry.finish i) :
    Protocol.step Input.timing program.env after (decoder i) =
      some (Protocol.advance Input.timing program.env after (decoder i)) ∧
      Protocol.complete (Protocol.advance Input.timing program.env after (decoder i)) = true := by
  constructor
  · apply decode_step Input.timing program.env after (decoder i) (kind i)
      (ProtocolBandValidity.single program.env _ (by
        change 0 < 59130+19656*i+19655+1-(59130+19656*i)
        omega))
    · intro empty
      have size : (Protocol.recordKeys program.env (decoder i).reads).length = 19656 := by
        simp [decoder, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
          nexpr_eval]
        omega
      rw [empty] at size
      contradiction
    · rfl
    · intro key member
      apply available i returned
      rw [key_ports i legal]
      exact List.mem_append_right _ member
    · exact ready
    · exact clock
  · exact decode_complete Input.timing program.env after (decoder i) (kind i)
      (covered i legal returned complete)

theorem from_caller (i : Nat) (legal : i < 3)
    {memory : Lifetimes.Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary CallerPrefixInstances.resident
      (ReadoutServices.epoch i) 2871 memory history)
    (fresh : CallerPrefixExecution.Fresh (CallerPrefixInstances.values i) history)
    (older : ∀ record ∈ history.records,
      ActivePrefixHistory.Below (CallerMaintenanceGeometry.syndrome i 0) record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ ReadoutServices.epoch i)
    (complete : Protocol.complete history = true) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (CallerMaintenanceChain.operations i) memory history 2871,
      Protocol.step Input.timing program.env result.protocolAfter (decoder i) =
        some (Protocol.advance Input.timing program.env result.protocolAfter (decoder i)) ∧
      Protocol.complete
        (Protocol.advance Input.timing program.env result.protocolAfter (decoder i)) = true := by
  obtain ⟨result, boundary, _, _, deadline, records⟩ :=
    CallerMaintenanceChain.from_caller i legal before fresh older ready
  exact ⟨result, step i legal records complete deadline boundary.ready.protocolClock⟩

#verify_clean key_ports
#verify_clean available
#verify_clean covered
#verify_clean kind
#verify_clean step
#verify_clean from_caller
end FormalRV.Examples.GE2021Readout.CallerDecodeAdmission
