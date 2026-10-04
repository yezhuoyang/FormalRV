import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.Execution.ProtocolHistory
import FormalRV.QParamSpecSys.Composition.ExecutionIterations

/-! Reuse a closed local execution on the caller's actual ready allocation and protocol history.
The proof preserves old records and exactly the surviving old routes. Private workspace may be
used and released internally. Fresh SSA identities and whole-call reservations remain separate
source obligations. The record-free repetition rule constructs all finite runs by induction;
it does not evaluate an expanded interpreter.
-/
namespace FormalRV.QParamSpecSys.ClosedExecutionEpoch
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

structure Boundary (inputs : List Key) (time bound : Nat)
    (memory : Ledger) (protocol : Protocol.State) : Prop where
  keys : memory.live.map Lease.key = inputs
  ready : ∀ lease ∈ memory.live, lease.busyUntil ≤ time
  memoryClock : memory.lastStart ≤ time
  sane : inputs.length ≤ memory.peak
  peak : memory.peak ≤ bound
  protocolClock : protocol.lastStart ≤ time
  complete : Protocol.complete protocol = true

/-- A local extraction may return pending syndrome records for its caller to decode.
Memory is ready for the next call; final protocol completion remains a separate obligation. -/
structure ReadyBoundary (inputs : List Key) (time bound : Nat)
    (memory : Ledger) (protocol : Protocol.State) : Prop where
  keys : memory.live.map Lease.key = inputs
  ready : ∀ lease ∈ memory.live, lease.busyUntil ≤ time
  memoryClock : memory.lastStart ≤ time
  sane : inputs.length ≤ memory.peak
  peak : memory.peak ≤ bound
  protocolClock : protocol.lastStart ≤ time

def Boundary.readyOnly {inputs : List Key} {time bound : Nat}
    {memory : Ledger} {protocol : Protocol.State}
    (saved : Boundary inputs time bound memory protocol) :
    ReadyBoundary inputs time bound memory protocol :=
  ⟨saved.keys, saved.ready, saved.memoryClock, saved.sane, saved.peak, saved.protocolClock⟩

theorem initial_boundary (inputs : List Key) (bound : Nat) (room : inputs.length ≤ bound) :
    Boundary inputs 0 bound (initial inputs) (Protocol.initial []) := by
  refine ⟨?_, ?_, Nat.le_refl _, Nat.le_refl _, room, Nat.le_refl _, rfl⟩
  · simp [initial, List.map_map, Function.comp_def]
  · intro lease member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl _

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {inputs : List Key} {bound period : Nat}

/-- Reuse a local run without discarding pending syndrome records. Its exact protocol output
retains all foreign records and precisely those old routes that survive this call. -/
theorem enter_ready
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary inputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (epoch : Nat) {memory : Ledger} {protocol : Protocol.State}
    (before : ReadyBoundary inputs epoch bound memory protocol)
    (apart : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env protocol op) :
    ∃ result : ExecutionComposition.Certificate timing env
        (ops.map (ClockTranslation.operation env epoch)) memory protocol bound,
      ReadyBoundary inputs (period + epoch) bound result.memoryAfter result.protocolAfter ∧
        result.protocolAfter = ProtocolFraming.framed
          (ProtocolHistory.retained env (ops.map (ClockTranslation.operation env epoch)) protocol)
          (ClockTranslation.protocol epoch saved.protocolAfter) := by
  have localMemory : run timing env (ops.map (ClockTranslation.operation env epoch))
      (ClockTranslation.memory epoch (initial inputs)) =
      some (ClockTranslation.memory epoch saved.memoryAfter) := by
    rw [ClockTranslation.memory_run, saved.lifetime]
    rfl
  obtain ⟨after, ran, same, peak, keys⟩ := LifetimeReadyReference.run_ready localMemory
    (inputs := inputs) (entry := epoch)
    (by intro op member; obtain ⟨op, _, rfl⟩ := List.mem_map.mp member; simp)
    (by simp [ClockTranslation.memory, ClockTranslation.lease, initial,
      List.map_map, Function.comp_def])
    (by intro lease member; simp only [ClockTranslation.memory, initial, List.map_map,
        Function.comp_def] at member
        obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
        simpa only [ClockTranslation.lease, Nat.zero_add] using (Nat.le_refl epoch))
    (by simp [ClockTranslation.memory, initial]) (Nat.le_refl _)
    before.keys before.ready before.memoryClock before.sane
  have localProtocol : Protocol.run timing env (ops.map (ClockTranslation.operation env epoch))
      ⟨[], [], epoch⟩ = some (ClockTranslation.protocol epoch saved.protocolAfter) := by
    have shifted : Protocol.run timing env (ops.map (ClockTranslation.operation env epoch))
        (ClockTranslation.protocol epoch (Protocol.initial [])) =
        some (ClockTranslation.protocol epoch saved.protocolAfter) := by
      rw [ClockTranslation.protocol_run, saved.protocol]
      rfl
    simpa only [Protocol.initial, ClockTranslation.protocol, List.map_nil, Nat.zero_add]
      using shifted
  have foreign : ∀ op ∈ ops.map (ClockTranslation.operation env epoch),
      ProtocolHistory.RecordsSeparate env protocol op := by
    intro op member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact apart original present
  have executed := ProtocolHistory.run_empty_entry localProtocol foreign
    (by intro empty; exact nonempty (List.map_eq_nil_iff.mp empty)) before.protocolClock
  let finalProtocol := ProtocolFraming.framed
    (ProtocolHistory.retained env (ops.map (ClockTranslation.operation env epoch)) protocol)
    (ClockTranslation.protocol epoch saved.protocolAfter)
  have boundPeak : after.peak ≤ bound := by rw [peak]; exact max_le before.peak returns.peak
  refine ⟨⟨after, finalProtocol, ran, executed, boundPeak⟩, ?_, rfl⟩
  refine ⟨keys.trans ((ClockLifetimeContract.memory_keys epoch saved.memoryAfter).trans
    returns.keys), ?_, ?_, ?_, boundPeak, ?_⟩
  · apply LifetimeReadyReference.normalized_ready same (Nat.le_add_left _ _)
    intro lease member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact Nat.add_le_add_right (returns.ready original present) epoch
  · apply LifetimeReadyReference.normalized_clock same (Nat.le_add_left _ _)
    exact Nat.add_le_add_right returns.memoryClock epoch
  · rw [peak]; exact before.sane.trans (Nat.le_max_left _ _)
  · exact Nat.add_le_add_right returns.protocolClock epoch

/-- Closed executions use the same ready-boundary construction and additionally establish
protocol completion. No second execution rule or interpreter is introduced. -/
theorem enter
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : Boundary inputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (epoch : Nat) {memory : Ledger} {protocol : Protocol.State}
    (before : Boundary inputs epoch bound memory protocol)
    (apart : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env protocol op) :
    ∃ result : ExecutionComposition.Certificate timing env
        (ops.map (ClockTranslation.operation env epoch)) memory protocol bound,
      Boundary inputs (period + epoch) bound result.memoryAfter result.protocolAfter := by
  obtain ⟨result, ready, exactProtocol⟩ :=
    enter_ready saved returns.readyOnly nonempty epoch before.readyOnly apart
  refine ⟨result, ready.keys, ready.ready, ready.memoryClock, ready.sane, ready.peak,
    ready.protocolClock, ?_⟩
  rw [exactProtocol, ProtocolHistory.complete_history, ClockTranslation.protocol_complete,
    before.complete, returns.complete]
  rfl

/-- Repeated closed record-free executions reuse their local proof at every period.
This statement alone does not supply global SSA or opaque source ownership. -/
theorem iterations
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : Boundary inputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (recordFree : ∀ op ∈ ops, ProtocolFraming.traffic env op = [])
    (n : Nat) :
    ∃ result : ExecutionComposition.Certificate timing env
        ((List.range n).flatMap (fun i ↦ ops.map (ClockTranslation.operation env (i * period))))
        (initial inputs) (Protocol.initial []) bound,
      Boundary inputs (n * period) bound result.memoryAfter result.protocolAfter := by
  have room : inputs.length ≤ bound :=
    (Lifetimes.run_peak_mono saved.lifetime).trans saved.peakBound
  induction n with
  | zero =>
      exact ⟨⟨initial inputs, Protocol.initial [], rfl, rfl, room⟩,
        by simpa only [Nat.zero_mul] using (initial_boundary inputs bound room)⟩
  | succ n ih =>
      obtain ⟨first, boundary⟩ := ih
      obtain ⟨next, returned⟩ := enter saved returns nonempty (n * period) boundary
        (by intro op member record _
            rw [recordFree op member]; simp)
      let result := ExecutionComposition.sequential first next
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨result, ?_⟩
      simpa only [Nat.succ_mul, Nat.add_comm] using returned

#verify_clean initial_boundary
#verify_clean Boundary.readyOnly
#verify_clean enter_ready
#verify_clean enter
#verify_clean iterations

end FormalRV.QParamSpecSys.ClosedExecutionEpoch
