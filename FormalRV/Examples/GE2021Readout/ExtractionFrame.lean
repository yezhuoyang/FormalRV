import FormalRV.Examples.GE2021Round.Repetition
import FormalRV.Examples.GE2021Round.LeafTemplate
import FormalRV.QParamSpecSys.CallExecution.ExecutionCallerFrame

/-! Keep surrounding readout allocations across arbitrarily many extraction rounds.
The fixed primitive footprint is checked once. Loop footprints and executions are
transported structurally. In particular, the 55 live surgery ancillas are not dropped
when the active extraction loop begins. This is an execution component, not full
readout admission: its caller must still prove the preceding and following operations. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionFrame
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def within (key : Lifetimes.Key) : Prop :=
  (key.1 = .data ∧ key.2 < 729) ∨ key.1 = .anc

theorem leaf_footprint : ∀ op ∈ LeafInput.leafOps,
    ∀ key ∈ LifetimeFrame.touched program.env op, within key := by
  have checked : LeafInput.leafOps.all (fun op ↦
      (LifetimeFrame.touched program.env op).all (fun key ↦
        decide ((key.1 = .data ∧ key.2 < 729) ∨ key.1 = .anc))) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq, within] using checked

theorem touched_image (quantum : Reg → Nat) (classical : CReg → Nat) (op : SysOp) :
    LifetimeFrame.touched program.env (RegisterOffset.operation program.env quantum classical op) =
      (LifetimeFrame.touched program.env op).map
        (RegisterOffset.frameRenaming quantum classical).qubit := by
  have image := RegisterOffset.image program.env quantum classical op
  simp only [LifetimeFrame.touched, LifetimeFrame.opened, image.allocated, image.work,
    image.used, image.released, List.map_append]

theorem repeated_footprint (n : Nat) : ∀ op ∈ Repetition.operations n,
    ∀ key ∈ LifetimeFrame.touched program.env op, within key := by
  intro op member key touched
  obtain ⟨i, _, loopMember⟩ := List.mem_flatMap.mp member
  obtain ⟨relocatedOp, bodyMember, rfl⟩ := List.mem_map.mp loopMember
  obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp bodyMember
  change key ∈ LifetimeFrame.touched program.env
    (RegisterOffset.operation program.env (Repetition.quantum i) (Repetition.classical i) original)
    at touched
  rw [touched_image] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  rcases leaf_footprint original leafMember old used with ⟨kind, bound⟩ | kind
  · left
    simpa [RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
      Repetition.quantum, kind] using bound
  · right
    exact kind

def relocated (n data ancilla syndrome : Nat) :=
  (Repetition.operations n).map (RegisterOffset.operation program.env
    (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))

def operations (n data ancilla syndrome epoch : Nat) :=
  (relocated n data ancilla syndrome).map (ClockTranslation.operation program.env epoch)

/-- Other data blocks and earlier caller ancillas remain outside the private extraction frame. -/
def outside (data ancilla : Nat) (lease : Lifetimes.Lease) : Prop :=
  (lease.key.1 = .data → lease.key.2 < data ∨ data + 729 ≤ lease.key.2) ∧
    (lease.key.1 = .anc → lease.key.2 < ancilla)

theorem separate (n data ancilla syndrome epoch : Nat) (foreign : List Lifetimes.Lease)
    (away : ∀ lease ∈ foreign, outside data ancilla lease) :
    LifetimeFraming.apart program.env foreign (operations n data ancilla syndrome epoch) := by
  intro op member key used occupied
  obtain ⟨relocatedOp, shiftedMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp shiftedMember
  change key ∈ LifetimeFrame.touched program.env (RegisterOffset.operation program.env
    (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) original) at used
  rw [touched_image] at used
  obtain ⟨old, originalUse, rfl⟩ := List.mem_map.mp used
  obtain ⟨lease, present, same⟩ := List.mem_map.mp occupied
  have register := congrArg Prod.fst same
  have index := congrArg Prod.snd same
  change lease.key.1 = old.1 at register
  change lease.key.2 = old.2 + LeafTemplate.qDelta data ancilla old.1 at index
  rcases repeated_footprint n original originalMember old originalUse with ⟨kind, bound⟩ | kind
  · have disjoint := (away lease present).1 (register.trans kind)
    simp only [kind, LeafTemplate.qDelta] at index
    omega
  · have disjoint := (away lease present).2 (register.trans kind)
    simp only [kind, LeafTemplate.qDelta] at index
    omega

noncomputable def saved (n : Nat) := (Repetition.all_counts n).choose

noncomputable def moved (n data ancilla syndrome epoch : Nat) :=
  ClockTranslation.execution epoch (ReadyExecutionTransport.rename
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    (RegisterOffset.images program.env (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome) (Repetition.operations n)) (saved n))

theorem moved_ready (n data ancilla syndrome epoch : Nat) :
    ClosedExecutionEpoch.ReadyBoundary
      (LeafExecution.inputs.map (RegisterOffset.frameRenaming
        (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome)).qubit)
      (353800 * n + epoch) 1358
      (moved n data ancilla syndrome epoch).memoryAfter
      (moved n data ancilla syndrome epoch).protocolAfter := by
  have localReady := ReadyExecutionTransport.ready
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    (RegisterOffset.images program.env (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome) (Repetition.operations n))
    (saved n) (Repetition.all_counts n).choose_spec.1
  refine ⟨?_, ?_, Nat.add_le_add_right localReady.memoryClock epoch,
    localReady.sane, localReady.peak, Nat.add_le_add_right localReady.protocolClock epoch⟩
  · simpa only [moved, ClockTranslation.execution, ClockTranslation.memory,
      List.map_map, Function.comp_def, ClockTranslation.lease] using localReady.keys
  · intro lease member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact Nat.add_le_add_right (localReady.ready original present) epoch

theorem nonempty (n : Nat) (positive : 0 < n) : Repetition.operations n ≠ [] := by
  cases n with
  | zero => omega
  | succ n =>
    intro empty
    unfold Repetition.operations at empty
    rw [List.range_succ, List.flatMap_append] at empty
    have last := (List.append_eq_nil_iff.mp empty).2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_eq_nil_iff, Repetition.body] at last
    exact LeafExecution.nonempty last

/-- Enter from the caller's actual data readiness and protocol history. No equality to a
fresh initial ledger is required. Retained memory and earlier peak remain caller-owned. -/
theorem enter (n data ancilla syndrome epoch : Nat) (positive : 0 < n)
    (memory : Lifetimes.Ledger) (protocol : Protocol.State)
    (foreign : List Lifetimes.Lease) (priorPeak : Nat)
    (before : ClosedExecutionEpoch.ReadyBoundary
      (LeafExecution.inputs.map (RegisterOffset.frameRenaming
        (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome)).qubit)
      epoch 1358 memory protocol)
    (away : ∀ lease ∈ foreign, outside data ancilla lease)
    (records : ∀ op ∈ relocated n data ancilla syndrome,
      ProtocolHistory.RecordsSeparate program.env protocol op)
    (foreignReady : ∀ lease ∈ foreign, lease.busyUntil ≤ 353800 * n + epoch) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (operations n data ancilla syndrome epoch)
        (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign memory))
        protocol (max priorPeak (foreign.length + 1358)),
      ClosedExecutionEpoch.ReadyBoundary
        (foreign.map Lifetimes.Lease.key ++ LeafExecution.inputs.map (RegisterOffset.frameRenaming
          (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome)).qubit)
        (353800 * n + epoch) (max priorPeak (foreign.length + 1358))
        result.memoryAfter result.protocolAfter := by
  let localSaved := ReadyExecutionTransport.rename
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    (RegisterOffset.images program.env (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome) (Repetition.operations n)) (saved n)
  have localReady := ReadyExecutionTransport.ready
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    (RegisterOffset.images program.env (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome) (Repetition.operations n))
    (saved n) (Repetition.all_counts n).choose_spec.1
  obtain ⟨entered, returned, _⟩ := ClosedExecutionEpoch.enter_ready localSaved localReady
    (fun empty ↦ nonempty n positive (List.map_eq_nil_iff.mp empty)) epoch before records
  have emptyRecords : ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env (Protocol.initial []) op := by
    intro op member record present
    simp [Protocol.initial] at present
  let result := ExecutionCallerFrame.certificate entered foreign (Protocol.initial []) priorPeak
    (separate n data ancilla syndrome epoch foreign away) emptyRecords
  exact ⟨result, ExecutionCallerFrame.ready entered foreign (Protocol.initial []) priorPeak
    (separate n data ancilla syndrome epoch foreign away) emptyRecords returned foreignReady⟩

/-- This caller rule retains actual leases and prior peak; pending caller records cannot vanish. -/
noncomputable def framed (n data ancilla syndrome epoch : Nat)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (away : ∀ lease ∈ foreign, outside data ancilla lease)
    (records : ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op) :=
  ExecutionCallerFrame.certificate (moved n data ancilla syndrome epoch)
    foreign history priorPeak (separate n data ancilla syndrome epoch foreign away) records

theorem peak (n data ancilla syndrome epoch : Nat)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (away : ∀ lease ∈ foreign, outside data ancilla lease)
    (records : ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op) :
    (framed n data ancilla syndrome epoch foreign history priorPeak away records).memoryAfter.peak ≤
      max priorPeak (foreign.length + 1358) :=
  (framed n data ancilla syndrome epoch foreign history priorPeak away records).peakBound

def surgery (base ready : Nat) : List Lifetimes.Lease :=
  (List.range 55).map (fun i ↦ ⟨(.anc, base + i), ready⟩)

theorem leaf_traffic : ∀ op ∈ LeafInput.leafOps,
    ∀ key ∈ ProtocolFraming.traffic program.env op, key.1 = .syndrome := by
  have checked : LeafInput.leafOps.all (fun op ↦
      (ProtocolFraming.traffic program.env op).all (fun key ↦ decide (key.1 = .syndrome))) =
      true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem repeated_traffic (n : Nat) : ∀ op ∈ Repetition.operations n,
    ∀ key ∈ ProtocolFraming.traffic program.env op, key.1 = .syndrome := by
  intro op member key touched
  obtain ⟨i, _, loopMember⟩ := List.mem_flatMap.mp member
  obtain ⟨relocatedOp, bodyMember, rfl⟩ := List.mem_map.mp loopMember
  obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp bodyMember
  change key ∈ ProtocolFraming.traffic program.env
    (RegisterOffset.operation program.env (Repetition.quantum i) (Repetition.classical i) original)
    at touched
  rw [Repetition.traffic_image] at touched
  obtain ⟨old, used, rfl⟩ := List.mem_map.mp touched
  exact leaf_traffic original leafMember old used

theorem history_separate (n data ancilla syndrome epoch : Nat) (history : Protocol.State)
    (older : ∀ record ∈ history.records, record.key.1 = .c) :
    ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op := by
  intro op member record present touched
  obtain ⟨relocatedOp, shiftedMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp shiftedMember
  have image := RegisterOffset.image program.env (LeafTemplate.qDelta data ancilla)
    (LeafTemplate.cDelta syndrome) original
  change record.key ∈ ProtocolFraming.traffic program.env (RegisterOffset.operation program.env
    (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) original) at touched
  have traffic : ProtocolFraming.traffic program.env (RegisterOffset.operation program.env
      (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) original) =
      (ProtocolFraming.traffic program.env original).map
        (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla)
          (LeafTemplate.cDelta syndrome)).classical := by
    simp only [ProtocolFraming.traffic, image.reads, image.writes, List.map_append]
  rw [traffic] at touched
  obtain ⟨old, used, equal⟩ := List.mem_map.mp touched
  have register := congrArg Prod.fst equal
  change old.1 = record.key.1 at register
  rw [repeated_traffic n original originalMember old used, older record present] at register
  cases register

theorem surgery_separate (data base ready : Nat) :
    ∀ lease ∈ surgery base ready, outside data (base + 55) lease := by
  intro lease member
  obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp present
  constructor
  · intro impossible
    cases impossible
  · intro _
    change base + i < base + 55
    omega

theorem surgery_peak (n data base syndrome epoch ready priorPeak : Nat)
    (history : Protocol.State)
    (records : ∀ op ∈ operations n data (base + 55) syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op) :
    (framed n data (base + 55) syndrome epoch (surgery base ready) history priorPeak
      (surgery_separate data base ready) records).memoryAfter.peak ≤ max priorPeak 1413 := by
  simpa only [surgery, List.length_map, List.length_range] using
    peak n data (base + 55) syndrome epoch (surgery base ready) history priorPeak
      (surgery_separate data base ready) records

/-- Resident data on either side of the active 729-qubit patch are retained too. -/
def otherData (left right ready : Nat) : List Lifetimes.Lease :=
  (List.range left).map (fun i ↦ ⟨(.data, i), ready⟩) ++
    (List.range right).map (fun i ↦ ⟨(.data, left + 729 + i), ready⟩)

theorem other_data_separate (left right ancilla ready : Nat) :
    ∀ lease ∈ otherData left right ready, outside left ancilla lease := by
  intro lease member
  rcases List.mem_append.mp member with before | after
  · obtain ⟨i, present, rfl⟩ := List.mem_map.mp before
    refine ⟨fun _ ↦ Or.inl (List.mem_range.mp present), ?_⟩
    intro impossible
    cases impossible
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp after
    refine ⟨fun _ ↦ Or.inr (Nat.le_add_right _ _), ?_⟩
    intro impossible
    cases impossible

theorem caller_separate (left right base ready : Nat) :
    ∀ lease ∈ otherData left right ready ++ surgery base ready,
      outside left (base + 55) lease := by
  intro lease member
  rcases List.mem_append.mp member with data | ancilla
  · exact other_data_separate left right (base + 55) ready lease data
  · exact surgery_separate left base ready lease ancilla

theorem caller_peak (n left right base syndrome epoch ready priorPeak : Nat)
    (history : Protocol.State)
    (records : ∀ op ∈ operations n left (base + 55) syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op) :
    (framed n left (base + 55) syndrome epoch (otherData left right ready ++ surgery base ready)
      history priorPeak (caller_separate left right base ready) records).memoryAfter.peak ≤
      max priorPeak (left + right + 1413) := by
  simpa only [otherData, surgery, List.length_append, List.length_map, List.length_range,
    Nat.add_assoc] using
    peak n left (base + 55) syndrome epoch (otherData left right ready ++ surgery base ready)
      history priorPeak (caller_separate left right base ready) records

/-- All old measurement records survive alongside all 728 new records per extraction. -/
theorem record_count (n data ancilla syndrome epoch : Nat)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (away : ∀ lease ∈ foreign, outside data ancilla lease)
    (records : ∀ op ∈ operations n data ancilla syndrome epoch,
      ProtocolHistory.RecordsSeparate program.env history op) :
    (framed n data ancilla syndrome epoch foreign history priorPeak away records).protocolAfter.records.length =
      history.records.length + 728 * n := by
  change (history.records ++ (moved n data ancilla syndrome epoch).protocolAfter.records).length = _
  rw [List.length_append]
  congr 1
  change (((saved n).protocolAfter.records.map _).map _).length = _
  rw [List.length_map, List.length_map]
  rw [saved, (Repetition.all_counts n).choose_spec.2]
  exact Repetition.record_count n

/-- A concrete, inhabited entry state with the readout's 54 earlier measurement records.
This is a component control; no claim is made here that the readout prefix produced it. -/
def controlHistory : Protocol.State :=
  ⟨(List.range 54).map (fun i ↦ ⟨(.c, i), 267840, none⟩), [], 267840⟩

theorem control_history : ∀ record ∈ controlHistory.records, record.key.1 = .c := by
  intro record member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  rfl

noncomputable def control (n : Nat) :=
  framed n 0 55 0 267840 (surgery 0 267840) controlHistory 784
    (surgery_separate 0 0 267840) (history_separate n 0 55 0 267840 controlHistory control_history)

theorem control_peak (n : Nat) : (control n).memoryAfter.peak ≤ 1413 :=
  surgery_peak n 0 0 0 267840 267840 784 controlHistory
    (history_separate n 0 55 0 267840 controlHistory control_history)

theorem control_records (n : Nat) : (control n).protocolAfter.records.length = 54 + 728 * n := by
  simpa only [controlHistory, List.length_map, List.length_range] using
    record_count n 0 55 0 267840 (surgery 0 267840) controlHistory 784
      (surgery_separate 0 0 267840) (history_separate n 0 55 0 267840 controlHistory control_history)

theorem control_returned (n : Nat) : (control n).memoryAfter.live.length = 784 ∧
    ∀ lease ∈ (control n).memoryAfter.live, lease.busyUntil ≤ 353800 * n + 267840 := by
  have ready := ExecutionCallerFrame.ready (moved n 0 55 0 267840)
    (surgery 0 267840) controlHistory 784
    (separate n 0 55 0 267840 (surgery 0 267840) (surgery_separate 0 0 267840))
    (history_separate n 0 55 0 267840 controlHistory control_history)
    (moved_ready n 0 55 0 267840)
    (by intro lease member
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
        exact Nat.le_add_left _ _)
  constructor
  · have count := congrArg List.length ready.keys
    simpa only [List.length_map, List.length_append, surgery, List.length_range,
      LeafExecution.inputs, VerifiedResources.dataInputs] using count
  · exact ready.ready

theorem twenty_seven : (control 27).memoryAfter.peak ≤ 1413 ∧
    (control 27).protocolAfter.records.length = 19710 :=
  ⟨control_peak 27, control_records 27⟩

#verify_clean leaf_footprint
#verify_clean repeated_footprint
#verify_clean separate
#verify_clean framed
#verify_clean moved_ready
#verify_clean nonempty
#verify_clean enter
#verify_clean peak
#verify_clean leaf_traffic
#verify_clean repeated_traffic
#verify_clean history_separate
#verify_clean surgery_separate
#verify_clean surgery_peak
#verify_clean other_data_separate
#verify_clean caller_separate
#verify_clean caller_peak
#verify_clean record_count
#verify_clean control
#verify_clean control_peak
#verify_clean control_records
#verify_clean control_returned
#verify_clean twenty_seven
end FormalRV.Examples.GE2021Readout.ExtractionFrame
