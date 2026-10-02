import FormalRV.Examples.GE2021Readout.ResidentSurgery
import FormalRV.Examples.GE2021Readout.ExtractionFrame

/-! Enter repeated extraction from the actual preparation/surgery return state. The saved
extraction proof is reused for every round count, with caller ancillas and other data resident.
This connects physical executions; identification with the active source loop is separate. -/
namespace FormalRV.Examples.GE2021Readout.ActiveExtractionExecution
open FormalRV.System.SysProg QParamSpecSys Lifetimes ClosedExecutionEpoch GE2021Round
open SurgerySource (env)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def mapping := RegisterOffset.frameRenaming
  (LeafTemplate.qDelta 0 55) (LeafTemplate.cDelta 0)

theorem fixed_inputs : LeafExecution.inputs.map mapping.qubit = LeafExecution.inputs := by
  simp [mapping, RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
    LeafTemplate.qDelta, LeafExecution.inputs, VerifiedResources.dataInputs,
    List.map_map, Function.comp_def]

noncomputable def renamed (rounds : Nat) := ReadyExecutionTransport.rename mapping
  (RegisterOffset.images env (LeafTemplate.qDelta 0 55) (LeafTemplate.cDelta 0)
    (Repetition.operations rounds)) (ExtractionFrame.saved rounds)

noncomputable def localSaved (rounds : Nat) : ExecutionComposition.Certificate Input.timing env
    (ExtractionFrame.relocated rounds 0 55 0) (initial LeafExecution.inputs)
    (Protocol.initial []) 1358 where
  memoryAfter := (renamed rounds).memoryAfter
  protocolAfter := (renamed rounds).protocolAfter
  lifetime := by simpa only [fixed_inputs] using (renamed rounds).lifetime
  protocol := (renamed rounds).protocol
  peakBound := (renamed rounds).peakBound

theorem local_return (rounds : Nat) : ReadyBoundary LeafExecution.inputs (353800*rounds) 1358
    (localSaved rounds).memoryAfter (localSaved rounds).protocolAfter := by
  simpa only [fixed_inputs] using ReadyExecutionTransport.ready mapping
    (RegisterOffset.images env (LeafTemplate.qDelta 0 55) (LeafTemplate.cDelta 0)
      (Repetition.operations rounds)) (ExtractionFrame.saved rounds)
    (Repetition.all_counts rounds).choose_spec.1

theorem local_records (rounds : Nat) : (localSaved rounds).protocolAfter.records.length =
    728 * rounds := by
  change ((ExtractionFrame.saved rounds).protocolAfter.records.map _).length = _
  rw [List.length_map, ExtractionFrame.saved, (Repetition.all_counts rounds).choose_spec.2]
  exact Repetition.record_count rounds

def otherData (extra : Nat) : List Key :=
  (List.range extra).map (fun i ↦ (.data, 729+i))
def ancillas : List Key := (List.range 55).map (fun i ↦ (.anc, i))
def foreign (extra : Nat) := otherData extra ++ ancillas

theorem apart (rounds extra : Nat) : LifetimeFraming.apart env (initial (foreign extra)).live
    (ExtractionFrame.relocated rounds 0 55 0) := by
  have shifted := ExtractionFrame.separate rounds 0 55 0 0 (initial (foreign extra)).live ?away
  · intro op member
    exact shifted (ClockTranslation.operation env 0 op) (List.mem_map.mpr ⟨op, member, rfl⟩)
  · intro lease member
    obtain ⟨key, present, rfl⟩ := List.mem_map.mp member
    rcases List.mem_append.mp present with data | ancilla
    · obtain ⟨index, _, rfl⟩ := List.mem_map.mp data
      constructor
      · intro _; right; change 729 ≤ 729+index; omega
      · intro impossible; cases impossible
    · obtain ⟨index, indexMember, rfl⟩ := List.mem_map.mp ancilla
      constructor
      · intro impossible; cases impossible
      · intro _; exact List.mem_range.mp indexMember

noncomputable def framed (rounds extra : Nat) :=
  ReadyPortExecution.framed (localSaved rounds) (foreign extra) (apart rounds extra)

theorem framed_return (rounds extra : Nat) :
    ReadyBoundary (foreign extra ++ LeafExecution.inputs) (353800*rounds)
      ((foreign extra).length + 1358) (framed rounds extra).memoryAfter
      (framed rounds extra).protocolAfter :=
  ReadyPortExecution.framed_return (localSaved rounds) (local_return rounds)
    (foreign extra) (apart rounds extra)

theorem foreign_length (extra : Nat) : (foreign extra).length = extra + 55 := by
  simp [foreign, otherData, ancillas]

theorem input_order (extra : Nat) : (ResidentSurgery.outputs (702+extra)).Perm
    (foreign extra ++ LeafExecution.inputs) := by
  have count : 27+(702+extra) = 729+extra := by omega
  have split : ResidentSurgery.inputs (702+extra) = LeafExecution.inputs ++ otherData extra := by
    simp [ResidentSurgery.inputs, LeafExecution.inputs, VerifiedResources.dataInputs,
      count, List.range_add, List.map_append, List.map_map, Function.comp_def, otherData]
  simpa only [ResidentSurgery.outputs, split, foreign, ancillas, List.append_assoc] using
    (List.perm_append_comm (l₁ := LeafExecution.inputs) (l₂ := foreign extra))

/-- A single contract application handles all extraction rounds and all untouched resident data.
The entry ledger and pending measurement records are produced by the actual compiled prefix. -/
theorem after_surgery (rounds extra : Nat) (positive : 0 < rounds) :
    ∃ result : ExecutionComposition.Certificate Input.timing env
        (PreparationSurgeryResources.sourceOps 0 ++
          ExtractionFrame.operations rounds 0 55 0 267840)
        (initial (ResidentSurgery.inputs (702+extra))) (Protocol.initial []) (extra+1413),
      ReadyPortExecution.Boundary (ResidentSurgery.outputs (702+extra))
        (353800*rounds+267840) (extra+1413) result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 54+728*rounds := by
  let first := ReadyPortExecution.weaken (ResidentSurgery.saved (702+extra))
    (show (ResidentSurgery.foreign (702+extra)).length+82 ≤ (foreign extra).length+1358 by
      simp only [ResidentSurgery.foreign, List.length_map, List.length_range, foreign_length]
      omega)
  have before : ReadyPortExecution.Boundary (foreign extra ++ LeafExecution.inputs) 267840
      ((foreign extra).length+1358) first.memoryAfter first.protocolAfter := by
    apply ((ResidentSurgery.returns (702+extra)).reorder (input_order extra)).weaken
    rw [foreign_length]
    omega
  have separate : ∀ op ∈ ExtractionFrame.relocated rounds 0 55 0,
      ProtocolHistory.RecordsSeparate env first.protocolAfter op := by
    intro op member
    exact ExtractionFrame.history_separate rounds 0 55 0 0 first.protocolAfter
      (ResidentSurgery.classical_records (702+extra)) (ClockTranslation.operation env 0 op)
      (List.mem_map.mpr ⟨op, member, rfl⟩)
  obtain ⟨second, returned, protocol⟩ := ReadyPortExecution.enter (framed rounds extra)
    (framed_return rounds extra) (by
      intro empty
      exact ExtractionFrame.nonempty rounds positive (List.map_eq_nil_iff.mp empty))
    267840 before separate
  have count : second.protocolAfter.records.length = 54+728*rounds := by
    rw [protocol]
    change (first.protocolAfter.records ++
      (ClockTranslation.protocol 267840 (framed rounds extra).protocolAfter).records).length = _
    have priorCount : first.protocolAfter.records.length = 54 :=
      ResidentSurgery.records (702+extra)
    rw [List.length_append, priorCount]
    change 54+(([] ++ (localSaved rounds).protocolAfter.records).map _).length = _
    simp only [List.nil_append, List.length_map, local_records]
  obtain ⟨result, ready, records⟩ := ReadyPortExecution.sequential first second
    (returned.reorder (input_order extra).symm)
  have finalCount := (congrArg List.length records).trans count
  have bound : (foreign extra).length+1358 = extra+1413 := by rw [foreign_length]
  exact bound ▸ ⟨result, ready, finalCount⟩

theorem three_patch_handoff :
    ∃ result : ExecutionComposition.Certificate Input.timing env
        (PreparationSurgeryResources.sourceOps 0 ++ ExtractionFrame.operations 27 0 55 0 267840)
        (initial (ResidentSurgery.inputs 2160)) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (ResidentSurgery.outputs 2160) 9820440 2871
        result.memoryAfter result.protocolAfter ∧ result.protocolAfter.records.length = 19710 :=
  after_surgery 27 1458 (by decide)

#verify_clean fixed_inputs
#verify_clean local_return
#verify_clean local_records
#verify_clean apart
#verify_clean framed_return
#verify_clean foreign_length
#verify_clean input_order
#verify_clean after_surgery
#verify_clean three_patch_handoff
end FormalRV.Examples.GE2021Readout.ActiveExtractionExecution
