import FormalRV.Examples.GE2021Readout.MaintenanceIterations
import FormalRV.Examples.GE2021Readout.ActivePrefixHistory

/-! One opaque call rule for any number of maintenance batches on a resident patch. The
caller proves only its port partition and fresh syndrome range. Its actual ledger, earlier
peak and pending records are passed through; the saved batch implementation is never unfolded. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceCall
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource ClosedExecutionEpoch
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem local_run (n data ancilla syndrome : Nat) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceIterations.operations n data ancilla syndrome 0)
        (Lifetimes.initial (MaintenanceIterations.inputs data)) (Protocol.initial []) 1358,
      ReadyBoundary (MaintenanceIterations.inputs data) (1073400*n) 1358
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 2184*n ∧
      Protocol.complete result.protocolAfter = true := by
  obtain ⟨result, ready, records, complete⟩ := MaintenanceIterations.all_counts
    n data ancilla syndrome 0 _ _
    (initial_boundary _ _ (by simp [MaintenanceIterations.inputs])).readyOnly
    (by simp [Protocol.initial])
  refine ⟨result, by simpa only [Nat.add_zero] using ready, ?_, complete⟩
  rw [records]
  exact MaintenanceIterations.count n data ancilla syndrome 0

noncomputable def saved (n data ancilla syndrome : Nat) :=
  (local_run n data ancilla syndrome).choose

theorem ready (n data ancilla syndrome : Nat) :
    ReadyBoundary (MaintenanceIterations.inputs data) (1073400*n) 1358
      (saved n data ancilla syndrome).memoryAfter (saved n data ancilla syndrome).protocolAfter :=
  (local_run n data ancilla syndrome).choose_spec.1

theorem count (n data ancilla syndrome : Nat) :
    (saved n data ancilla syndrome).protocolAfter.records.length = 2184*n :=
  (local_run n data ancilla syndrome).choose_spec.2.1

theorem complete (n data ancilla syndrome : Nat) :
    Protocol.complete (saved n data ancilla syndrome).protocolAfter = true :=
  (local_run n data ancilla syndrome).choose_spec.2.2

theorem traffic (n data ancilla syndrome epoch : Nat) :
    ∀ op ∈ MaintenanceIterations.operations n data ancilla syndrome epoch,
      ∀ key ∈ ProtocolFraming.traffic program.env op,
        key.1 = .syndrome ∧ syndrome ≤ key.2 ∧ key.2 < syndrome+2184*n := by
  intro op member key touched
  obtain ⟨i, index, loopMember⟩ := List.mem_flatMap.mp member
  obtain ⟨relocated, bodyMember, rfl⟩ := List.mem_map.mp loopMember
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
  change key ∈ ProtocolFraming.traffic program.env (RegisterOffset.operation program.env
    (MaintenanceIterations.quantum data ancilla i)
    (MaintenanceIterations.classical syndrome i) original) at touched
  rw [MaintenanceIterations.traffic_image] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  have bounded := MaintenanceIterations.local_traffic original originalMember old used
  have earlier := List.mem_range.mp index
  refine ⟨bounded.1, ?_, ?_⟩
  · change syndrome ≤ old.2+(syndrome+2184*i); omega
  · change old.2+(syndrome+2184*i) < syndrome+2184*n; omega

theorem fresh (n data ancilla syndrome epoch : Nat) (history : Protocol.State)
    (older : ∀ record ∈ history.records, Below syndrome record.key) :
    ∀ op ∈ MaintenanceIterations.operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op := by
  intro op member record present touched
  have used := traffic n data ancilla syndrome epoch op member record.key touched
  rcases older record present with other | lower
  · exact other used.1
  · omega

theorem shifted (n data ancilla syndrome epoch : Nat) :
    (MaintenanceIterations.operations n data ancilla syndrome 0).map
        (ClockTranslation.operation program.env epoch) =
      MaintenanceIterations.operations n data ancilla syndrome epoch := by
  simp only [MaintenanceIterations.operations, List.map_flatMap, List.map_map,
    Function.comp_def, FrameArithmetic.clock_add, Nat.add_zero]

theorem nonempty (n data ancilla syndrome : Nat) (positive : 0 < n) :
    MaintenanceIterations.operations n data ancilla syndrome 0 ≠ [] := by
  cases n with
  | zero => omega
  | succ n =>
    intro empty
    unfold MaintenanceIterations.operations at empty
    rw [List.range_succ, List.flatMap_append] at empty
    have last := (List.append_eq_nil_iff.mp empty).2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_eq_nil_iff, MaintenanceIterations.body] at last
    have decoderEmpty := (List.append_eq_nil_iff.mp last).2
    simp at decoderEmpty

/-- The interface carries every resident port and the exact old record prefix. Maintenance
closes its own records and cannot make a caller's pending syndrome disappear. -/
theorem enter (n data ancilla syndrome epoch : Nat) (positive : 0 < n)
    (foreign ports : List Lifetimes.Key) (memory : Lifetimes.Ledger) (history : Protocol.State)
    (before : ReadyPortExecution.Boundary ports epoch (foreign.length+1358) memory history)
    (partition : ports.Perm (foreign ++ MaintenanceIterations.inputs data))
    (away : ∀ lease ∈ (Lifetimes.initial foreign).live,
      ExtractionFrame.outside data ancilla lease)
    (older : ∀ record ∈ history.records, Below syndrome record.key) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceIterations.operations n data ancilla syndrome epoch) memory history
        (foreign.length+1358),
      ReadyPortExecution.Boundary ports (1073400*n+epoch) (foreign.length+1358)
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+2184*n ∧
      (∀ record ∈ result.protocolAfter.records, Below (syndrome+2184*n) record.key) ∧
      Protocol.complete result.protocolAfter = Protocol.complete history ∧
      ∃ newRecords, result.protocolAfter.records = history.records ++ newRecords := by
  have separate := MaintenanceIterations.separate n data ancilla syndrome 0
    (Lifetimes.initial foreign).live away
  let framed := ReadyPortExecution.framed (saved n data ancilla syndrome) foreign separate
  have returned := ReadyPortExecution.framed_return (saved n data ancilla syndrome)
    (ready n data ancilla syndrome) foreign separate
  obtain ⟨call, boundary, protocol⟩ := ReadyPortExecution.enter framed returned
    (nonempty n data ancilla syndrome positive) epoch (before.reorder partition)
    (fresh n data ancilla syndrome 0 history older)
  have recordCount : call.protocolAfter.records.length = history.records.length+2184*n := by
    rw [protocol]
    change (history.records ++
      (ClockTranslation.protocol epoch framed.protocolAfter).records).length = _
    simp only [List.length_append, ClockTranslation.protocol, List.length_map]
    change history.records.length+([] ++
      (saved n data ancilla syndrome).protocolAfter.records).length = _
    rw [List.nil_append, count]
  have preserved : Protocol.complete call.protocolAfter = Protocol.complete history := by
    rw [protocol, ProtocolHistory.complete_history, ClockTranslation.protocol_complete]
    change (Protocol.complete history && Protocol.complete
      (saved n data ancilla syndrome).protocolAfter) = Protocol.complete history
    rw [complete, Bool.and_true]
  have bounds : ∀ record ∈ call.protocolAfter.records,
      Below (syndrome+2184*n) record.key := by
    apply ExecutionFootprints.record_invariant
      (predicate := Below (syndrome+2184*n)) call.protocol
    · intro record present
      rcases older record present with other | lower
      · exact Or.inl other
      · exact Or.inr (by omega)
    · intro op member key written
      rw [shifted] at member
      exact Or.inr (traffic n data ancilla syndrome epoch op member key
        (List.mem_append_right _ written)).2.2
  have exactRecords : ∃ newRecords, call.protocolAfter.records = history.records ++ newRecords :=
    ⟨_, congrArg Protocol.State.records protocol⟩
  rw [← shifted n data ancilla syndrome epoch]
  exact ⟨call, boundary.reorder partition.symm, recordCount, bounds, preserved, exactRecords⟩

#verify_clean local_run
#verify_clean ready
#verify_clean count
#verify_clean complete
#verify_clean traffic
#verify_clean fresh
#verify_clean shifted
#verify_clean nonempty
#verify_clean enter
end FormalRV.Examples.GE2021Readout.MaintenanceCall
