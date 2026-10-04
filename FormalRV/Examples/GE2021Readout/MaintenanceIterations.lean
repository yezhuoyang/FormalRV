import FormalRV.Examples.GE2021Readout.MaintenanceBatch
import FormalRV.Examples.GE2021Readout.ExtractionFrame
import FormalRV.QParamSpecSys.Closed.ClosedRecordIterations

/-! Compose any number of three-round maintenance batches. One saved batch is transported
to fresh ancilla and syndrome frames. The proof remains the same size for nine or any number
of batches. Existing pending records survive unchanged; only the new batch records are decoded.
This module establishes execution and boundaries, not whole-source ownership or admission. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceIterations
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def quantum (data ancilla i : Nat) := LeafTemplate.qDelta data (ancilla + 2184 * i)
def classical (syndrome i : Nat) := LeafTemplate.cDelta (syndrome + 2184 * i)
def mapping (data ancilla syndrome i : Nat) :=
  RegisterOffset.frameRenaming (quantum data ancilla i) (classical syndrome i)
def inputs (data : Nat) := (List.range 729).map (fun i ↦ (Reg.data, i + data))
def body (data ancilla syndrome i : Nat) := (MaintenanceBatch.operations 3).map
  (RegisterOffset.operation program.env (quantum data ancilla i) (classical syndrome i))
def operations (n data ancilla syndrome epoch : Nat) := (List.range n).flatMap (fun i ↦
  (body data ancilla syndrome i).map (ClockTranslation.operation program.env (1073400*i + epoch)))

theorem inputs_fixed (data ancilla syndrome i : Nat) :
    LeafExecution.inputs.map (mapping data ancilla syndrome i).qubit = inputs data := by
  simp [LeafExecution.inputs, VerifiedResources.dataInputs, inputs, List.map_map, Function.comp_def,
    mapping, RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
    quantum, LeafTemplate.qDelta]

noncomputable def moved (data ancilla syndrome i : Nat) := ReadyExecutionTransport.rename
  (mapping data ancilla syndrome i)
  (RegisterOffset.images program.env (quantum data ancilla i) (classical syndrome i)
    (MaintenanceBatch.operations 3)) (MaintenanceBatch.saved 3 (by decide))

noncomputable def saved (data ancilla syndrome i : Nat) :
    ExecutionComposition.Certificate timing program.env (body data ancilla syndrome i)
      (Lifetimes.initial (inputs data)) (Protocol.initial []) 1358 where
  memoryAfter := (moved data ancilla syndrome i).memoryAfter
  protocolAfter := (moved data ancilla syndrome i).protocolAfter
  lifetime := by simpa only [inputs_fixed] using (moved data ancilla syndrome i).lifetime
  protocol := (moved data ancilla syndrome i).protocol
  peakBound := (moved data ancilla syndrome i).peakBound

theorem ready (data ancilla syndrome i : Nat) :
    Boundary (inputs data) 1073400 1358
      (saved data ancilla syndrome i).memoryAfter (saved data ancilla syndrome i).protocolAfter := by
  have localReady := ReadyExecutionTransport.ready (mapping data ancilla syndrome i)
    (RegisterOffset.images program.env (quantum data ancilla i) (classical syndrome i)
      (MaintenanceBatch.operations 3)) (MaintenanceBatch.saved 3 (by decide))
    (MaintenanceBatch.boundary 3 (by decide)).readyOnly
  have returned : ReadyBoundary (inputs data) 1073400 1358
      (saved data ancilla syndrome i).memoryAfter (saved data ancilla syndrome i).protocolAfter :=
    by simpa only [inputs_fixed] using localReady
  refine ⟨returned.keys, returned.ready, returned.memoryClock, returned.sane,
    returned.peak, returned.protocolClock, ?_⟩
  change Protocol.complete (IdentityTransport.protocol (mapping data ancilla syndrome i) _) = true
  rw [IdentityTransport.protocol_complete]
  exact (MaintenanceBatch.boundary 3 (by decide)).complete

theorem local_traffic : ∀ op ∈ MaintenanceBatch.operations 3,
    ∀ key ∈ ProtocolFraming.traffic program.env op,
      key.1 = .syndrome ∧ key.2 < 2184 := by
  intro op member key touched
  rcases List.mem_append.mp member with rounds | decode
  · refine ⟨ExtractionFrame.repeated_traffic 3 op rounds key touched, ?_⟩
    obtain ⟨i, index, loopMember⟩ := List.mem_flatMap.mp rounds
    obtain ⟨relocatedOp, roundMember, rfl⟩ := List.mem_map.mp loopMember
    obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp roundMember
    change key ∈ ProtocolFraming.traffic program.env
      (RegisterOffset.operation program.env (Repetition.quantum i) (Repetition.classical i)
        original) at touched
    rw [Repetition.traffic_image] at touched
    obtain ⟨old, originalUse, rfl⟩ := List.mem_map.mp touched
    have bound := Repetition.local_traffic original leafMember old originalUse
    have earlier := List.mem_range.mp index
    change old.2 + 728*i < 2184
    omega
  · have same := List.mem_singleton.mp decode
    subst op
    have checked : (ProtocolFraming.traffic program.env (MaintenanceBatch.decoder 3)).all
        (fun k ↦ decide (k.1 = .syndrome ∧ k.2 < 2184)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked key touched)

theorem traffic_image (data ancilla syndrome i : Nat) (op : SysOp) :
    ProtocolFraming.traffic program.env
      (RegisterOffset.operation program.env (quantum data ancilla i) (classical syndrome i) op) =
    (ProtocolFraming.traffic program.env op).map (mapping data ancilla syndrome i).classical := by
  have image := RegisterOffset.image program.env (quantum data ancilla i) (classical syndrome i) op
  simp only [ProtocolFraming.traffic, image.reads, image.writes, List.map_append]
  rfl

theorem fresh (data ancilla syndrome i j : Nat) (earlier : j < i) (op : SysOp)
    (member : op ∈ body data ancilla syndrome i) (record : Protocol.Record)
    (produced : record ∈ (saved data ancilla syndrome j).protocolAfter.records) :
    record.key ∉ ProtocolFraming.traffic program.env op := by
  obtain ⟨originalOp, opMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨originalRecord, recordMember, rfl⟩ := List.mem_map.mp produced
  rw [traffic_image]
  intro present
  obtain ⟨key, _, equal⟩ := List.mem_map.mp present
  have upper := (MaintenanceBatch.records_bounds 3 (by decide) originalRecord recordMember).2
  have same := congrArg Prod.snd equal
  change key.2 + (syndrome + 2184*i) = originalRecord.key.2 + (syndrome + 2184*j) at same
  omega

/-- Earlier syndrome frames and arbitrary classical-register records remain untouched. -/
theorem history_fresh (data ancilla syndrome i : Nat) (history : Protocol.State)
    (older : ∀ record ∈ history.records, record.key.1 ≠ .syndrome ∨ record.key.2 < syndrome) :
    ∀ op ∈ body data ancilla syndrome i, ProtocolHistory.RecordsSeparate program.env history op := by
  intro op member record present touched
  obtain ⟨originalOp, opMember, rfl⟩ := List.mem_map.mp member
  rw [traffic_image] at touched
  obtain ⟨key, used, equal⟩ := List.mem_map.mp touched
  have kind := (local_traffic originalOp opMember key used).1
  have tag := congrArg Prod.fst equal
  have index := congrArg Prod.snd equal
  change key.1 = record.key.1 at tag
  change key.2 + (syndrome + 2184*i) = record.key.2 at index
  rcases older record present with other | lower
  · exact other (tag.symm.trans kind)
  · omega

theorem all_counts (n data ancilla syndrome epoch : Nat)
    (memory : Lifetimes.Ledger) (history : Protocol.State)
    (before : ReadyBoundary (inputs data) epoch 1358 memory history)
    (older : ∀ record ∈ history.records, record.key.1 ≠ .syndrome ∨ record.key.2 < syndrome) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (operations n data ancilla syndrome epoch) memory history 1358,
      ReadyBoundary (inputs data) (1073400*n + epoch) 1358
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = history.records ++ (List.range n).flatMap (fun i ↦
        (ClockTranslation.protocol (1073400*i + epoch)
          (saved data ancilla syndrome i).protocolAfter).records) ∧
      Protocol.complete result.protocolAfter = Protocol.complete history := by
  apply ClosedRecordIterations.iterations (fun i ↦ 1073400*i + epoch)
    (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
    (body data ancilla syndrome) (saved data ancilla syndrome)
  · intro i
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_sub_add_right,
      Nat.add_sub_cancel_left] using ready data ancilla syndrome i
  · intro i empty
    have localEmpty := List.map_eq_nil_iff.mp empty
    have := (List.append_eq_nil_iff.mp localEmpty).2
    simp at this
  · simpa only [Nat.mul_zero, Nat.zero_add] using before
  · exact fun i ↦ history_fresh data ancilla syndrome i history older
  · exact fresh data ancilla syndrome

theorem separate (n data ancilla syndrome epoch : Nat) (foreign : List Lifetimes.Lease)
    (away : ∀ lease ∈ foreign, ExtractionFrame.outside data ancilla lease) :
    LifetimeFraming.apart program.env foreign (operations n data ancilla syndrome epoch) := by
  intro op member key used occupied
  obtain ⟨i, _, loopMember⟩ := List.mem_flatMap.mp member
  obtain ⟨relocatedOp, bodyMember, rfl⟩ := List.mem_map.mp loopMember
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp bodyMember
  rcases List.mem_append.mp originalMember with round | decoder
  · have localAway : ∀ lease ∈ foreign,
        ExtractionFrame.outside data (ancilla + 2184*i) lease := by
      intro lease present
      refine ⟨(away lease present).1, ?_⟩
      intro tag
      have prior := (away lease present).2 tag
      omega
    exact ExtractionFrame.separate 3 data (ancilla + 2184*i) (syndrome + 2184*i)
      (1073400*i + epoch) foreign localAway _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨original, round, rfl⟩, rfl⟩) key used occupied
  · have same := List.mem_singleton.mp decoder
    subst original
    change key ∈ ([] : List Lifetimes.Key) at used
    exact List.not_mem_nil used

/-- Caller data, live surgery ancillas, pending records and historical peaks all cross the loop. -/
theorem framed (n data ancilla syndrome epoch : Nat)
    (memory : Lifetimes.Ledger) (history : Protocol.State)
    (before : ReadyBoundary (inputs data) epoch 1358 memory history)
    (older : ∀ record ∈ history.records, record.key.1 ≠ .syndrome ∨ record.key.2 < syndrome)
    (foreign : List Lifetimes.Lease) (priorPeak : Nat)
    (away : ∀ lease ∈ foreign, ExtractionFrame.outside data ancilla lease)
    (foreignReady : ∀ lease ∈ foreign, lease.busyUntil ≤ 1073400*n + epoch) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (operations n data ancilla syndrome epoch)
        (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign memory)) history
        (max priorPeak (foreign.length + 1358)),
      ReadyBoundary (foreign.map Lifetimes.Lease.key ++ inputs data) (1073400*n + epoch)
        (max priorPeak (foreign.length + 1358)) result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = history.records ++ (List.range n).flatMap (fun i ↦
        (ClockTranslation.protocol (1073400*i + epoch)
          (saved data ancilla syndrome i).protocolAfter).records) ∧
      Protocol.complete result.protocolAfter = Protocol.complete history := by
  obtain ⟨localRun, ready, records, complete⟩ :=
    all_counts n data ancilla syndrome epoch memory history before older
  have quantum := separate n data ancilla syndrome epoch foreign away
  have empty : ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env (Protocol.initial []) op := by
    intro op member record present
    simp [Protocol.initial] at present
  let result := ExecutionCallerFrame.certificate localRun foreign (Protocol.initial [])
    priorPeak quantum empty
  refine ⟨result, ExecutionCallerFrame.ready localRun foreign (Protocol.initial [])
    priorPeak quantum empty ready foreignReady, records, complete⟩

theorem count (n data ancilla syndrome epoch : Nat) :
    ((List.range n).flatMap (fun i ↦
      (ClockTranslation.protocol (1073400*i + epoch)
        (saved data ancilla syndrome i).protocolAfter).records)).length = 2184*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      change 2184*n + (((MaintenanceBatch.saved 3 (by decide)).protocolAfter.records.map _).map
        _).length = _
      rw [List.length_map, List.length_map, MaintenanceBatch.record_count]
      omega

/-- Nine batches are exactly the 27 rounds and 9,660,600 ns written in the readout loop. -/
theorem nine_batches : 3*9 = 27 ∧ 1073400*9 = 9660600 ∧ 2184*9 = 19656 := by decide +kernel

#verify_clean inputs_fixed
#verify_clean saved
#verify_clean ready
#verify_clean local_traffic
#verify_clean fresh
#verify_clean history_fresh
#verify_clean all_counts
#verify_clean separate
#verify_clean framed
#verify_clean count
#verify_clean nine_batches
end FormalRV.Examples.GE2021Readout.MaintenanceIterations
