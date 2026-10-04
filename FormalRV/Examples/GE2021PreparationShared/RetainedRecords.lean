import FormalRV.Examples.GE2021PreparationShared.RetainedStorage
import FormalRV.QParamSpecSys.Public.PublicDecodedFromExecution

/-! Seal every syndrome and decoding effect of the returning preparation.
The encoder and maintenance execution proofs are reused through their boundaries. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedRecords
open FormalRV.System.SysProg QParamSpecSys EncoderInput RetainedPreparation
open Protocol PublicProtocolContract PublicRecordIterations
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem outputs_range : outputs RetainedInput.declaration env = PreparationProtocol.keys 0 19656 := by
  change (List.range 19656).map (fun i ↦ (CReg.syndrome, 0 + i)) ++ [] = _
  exact List.append_nil _

theorem wellFormed : WellFormed RetainedInput.declaration env := by
  refine ⟨List.nodup_nil, ?_, List.disjoint_nil_left _,
    (show ([] : List RecordKey) ⊆ [] from List.Subset.refl _),
    (show _ ⊆ [] ++ _ from List.subset_append_right _ _),
    List.nil_subset _, (by change ∀ key ∈ ([] : List RecordKey), _; simp),
    List.disjoint_nil_left _⟩
  rw [outputs_range]
  exact List.nodup_range.map (by intro i j same; exact Nat.add_left_cancel (congrArg Prod.snd same))

theorem execution : ∃ after, Protocol.run Input.timing env ops (Protocol.initial []) = some after ∧
    Ready (PreparationProtocol.keys 0 19656) 11396320 after ∧ Protocol.complete after = true := by
  obtain ⟨encoded, first, noRecords, clock⟩ := WholeProtocol.encoder_run
  obtain ⟨maintained, second, ready, complete⟩ := PreparationProtocolSource.protocol []
  have next := ProtocolHistory.run_empty_entry (foreign := encoded) second
    (by intro op member record absent; simp [noRecords] at absent)
    WholeProtocol.maintenance_nonempty clock
  refine ⟨_, PublicProtocolContract.sequence first next, ?_, ?_⟩
  · refine ⟨?_, ?_, ready.clock⟩
    · simpa only [ProtocolFraming.framed, ProtocolHistory.retained, noRecords,
        List.nil_append] using ready.keys
    · simpa only [ProtocolFraming.framed, ProtocolHistory.retained, noRecords,
        List.nil_append] using ready.ready
  · simpa only [Protocol.complete, ProtocolFraming.framed, ProtocolHistory.retained,
      noRecords, List.nil_append] using complete

noncomputable def certificate : Certificate RetainedInput.declaration Input.timing env
    0 11396320 ops := by
  apply PublicDecodedFromExecution.close wellFormed rfl rfl rfl
  · intro key member
    rw [outputs_range] at member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    rfl
  · intro empty
    have work := RetainedStorage.routing_work
    rw [empty] at work
    contradiction
  · exact Nat.zero_le _
  · exact execution.choose_spec.1
  · rw [outputs_range]
    exact execution.choose_spec.2.1.keys
  · exact execution.choose_spec.2.2
  · exact upper

#verify_clean outputs_range
#verify_clean wellFormed
#verify_clean execution
#verify_clean certificate
end FormalRV.Examples.GE2021PreparationShared.RetainedRecords
