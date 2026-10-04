import FormalRV.QParamSpecSys.CallExecution.ReadyOutputExecution
import FormalRV.QParamSpecSys.CallExecution.ReadyPermutedExecution
import FormalRV.QParamSpecSys.CallExecution.ExecutionCallerFrame
import FormalRV.QParamSpecSys.CallExecution.ReadyExecutionComposition

/-! Call and frame rules with unordered physical interfaces. The assertion wraps the existing
ready boundary; it introduces no new execution semantics. Permuting a lease list is not a
physical operation. All identities, readiness times, protocol effects and peaks are retained. -/
namespace FormalRV.QParamSpecSys.ReadyPortExecution
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

structure Boundary (ports : List Key) (time bound : Nat)
    (memory : Ledger) (protocol : Protocol.State) : Prop where
  ready : ReadyBoundary (memory.live.map Lease.key) time bound memory protocol
  ports : (memory.live.map Lease.key).Perm ports

theorem Boundary.of_ready {ports : List Key} {time bound : Nat}
    {memory : Ledger} {protocol : Protocol.State}
    (saved : ReadyBoundary ports time bound memory protocol) :
    Boundary ports time bound memory protocol := by
  refine ⟨?_, ?_⟩
  · simpa only [saved.keys] using saved
  · rw [saved.keys]

theorem Boundary.reorder {a b : List Key} {time bound : Nat}
    {memory : Ledger} {protocol : Protocol.State}
    (saved : Boundary a time bound memory protocol) (same : a.Perm b) :
    Boundary b time bound memory protocol := ⟨saved.ready, saved.ports.trans same⟩

/-- The consequence rule enlarges a budget without changing any state or historical peak. -/
theorem Boundary.weaken {ports : List Key} {time small large : Nat}
    {memory : Ledger} {protocol : Protocol.State}
    (saved : Boundary ports time small memory protocol) (room : small ≤ large) :
    Boundary ports time large memory protocol :=
  ⟨⟨saved.ready.keys, saved.ready.ready, saved.ready.memoryClock, saved.ready.sane,
    saved.ready.peak.trans room, saved.ready.protocolClock⟩, saved.ports⟩

def weaken {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {memory : Ledger} {protocol : Protocol.State} {small large : Nat}
    (saved : ExecutionComposition.Certificate timing env ops memory protocol small)
    (room : small ≤ large) :
    ExecutionComposition.Certificate timing env ops memory protocol large where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := saved.lifetime
  protocol := saved.protocol
  peakBound := saved.peakBound.trans room

/-- Sequence contracts by their ports, without reducing either implementation. -/
theorem sequential {timing : SysParams} {env : String → Nat} {a b : List SysOp}
    {memory : Ledger} {protocol : Protocol.State} {bound finish : Nat} {outputs : List Key}
    (first : ExecutionComposition.Certificate timing env a memory protocol bound)
    (second : ExecutionComposition.Certificate timing env b
      first.memoryAfter first.protocolAfter bound)
    (ready : Boundary outputs finish bound second.memoryAfter second.protocolAfter) :
    ∃ result : ExecutionComposition.Certificate timing env (a ++ b) memory protocol bound,
      Boundary outputs finish bound result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = second.protocolAfter.records := by
  obtain ⟨result, returned, records⟩ :=
    ReadyExecutionComposition.sequential first second ready.ready
  exact ⟨result, (Boundary.of_ready returned).reorder ready.ports, records⟩

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {inputs outputs : List Key} {bound period : Nat}

/-- Return newly allocated ports as well as borrowed ports, regardless of their list order. -/
theorem reordered_return
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary outputs period bound saved.memoryAfter saved.protocolAfter)
    {actual : List Key} (order : actual.Perm inputs) :
    Boundary outputs period bound (ReadyPermutedExecution.reorder order saved).memoryAfter
      (ReadyPermutedExecution.reorder order saved).protocolAfter := by
  let moved := LifetimePermutedInputs.transport saved.lifetime order
  have keys : (moved.ledger.live.map Lease.key).Perm outputs := by
    rw [← returns.keys]
    exact moved.returned
  unfold ReadyPermutedExecution.reorder
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, returns.protocolClock⟩, keys⟩
  · intro lease member
    exact returns.ready lease (moved.equivalent.live.mem_iff.mp member)
  · exact moved.equivalent.clock.trans_le returns.memoryClock
  · change (moved.ledger.live.map Lease.key).length ≤ moved.ledger.peak
    rw [keys.length_eq, LifetimePermutedInputs.exact_peak saved.lifetime order]
    exact returns.sane
  · exact (LifetimePermutedInputs.exact_peak saved.lifetime order).le.trans saved.peakBound

/-- A Hoare-style call rule: only the actual ready ports and record separation are caller work. -/
theorem enter
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary outputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (epoch : Nat) {memory : Ledger} {protocol : Protocol.State}
    (before : Boundary inputs epoch bound memory protocol)
    (apart : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env protocol op) :
    ∃ result : ExecutionComposition.Certificate timing env
        (ops.map (ClockTranslation.operation env epoch)) memory protocol bound,
      Boundary outputs (period + epoch) bound result.memoryAfter result.protocolAfter ∧
      result.protocolAfter = ProtocolFraming.framed
        (ProtocolHistory.retained env (ops.map (ClockTranslation.operation env epoch)) protocol)
        (ClockTranslation.protocol epoch saved.protocolAfter) := by
  have movedReturn := reordered_return saved returns before.ports
  obtain ⟨result, ready, exactProtocol⟩ := ReadyOutputExecution.enter
    (ReadyPermutedExecution.reorder before.ports saved) movedReturn.ready nonempty epoch
    before.ready apart
  refine ⟨result, (Boundary.of_ready ready).reorder movedReturn.ports, ?_⟩
  simpa only [ReadyPermutedExecution.protocol_after] using exactProtocol

/-- Add untouched resident qubits once to a saved local contract. Its implementation stays opaque. -/
def framed
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (foreign : List Key)
    (apart : LifetimeFraming.apart env (initial foreign).live ops) :
    ExecutionComposition.Certificate timing env ops (initial (foreign ++ inputs))
      (Protocol.initial []) (foreign.length + bound) := by
  have prior := ExecutionCallerFrame.certificate saved (initial foreign).live
    (Protocol.initial []) 0 apart (by
      intro op member record present
      simp [Protocol.initial] at present)
  refine ⟨prior.memoryAfter, prior.protocolAfter, ?_, ?_, ?_⟩
  · simpa only [LifetimeFraming.remembering, LifetimeFraming.framed, initial,
      List.map_append, List.length_append, List.length_map, Nat.zero_max] using prior.lifetime
  · simpa only [ProtocolFraming.framed, Protocol.initial, List.nil_append] using prior.protocol
  · simpa only [initial, List.length_map, Nat.zero_max] using prior.peakBound

theorem framed_return
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary outputs period bound saved.memoryAfter saved.protocolAfter)
    (foreign : List Key)
    (apart : LifetimeFraming.apart env (initial foreign).live ops) :
    ReadyBoundary (foreign ++ outputs) period (foreign.length + bound)
      (framed saved foreign apart).memoryAfter (framed saved foreign apart).protocolAfter := by
  have result := ExecutionCallerFrame.ready saved (initial foreign).live
    (Protocol.initial []) 0 apart (by
      intro op member record present
      simp [Protocol.initial] at present) returns (by
      intro lease member
      obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
      exact Nat.zero_le _)
  simpa only [framed, initial, List.map_map, Function.comp_def, List.map_id',
    List.length_map, Nat.zero_max] using result

#verify_clean Boundary.of_ready
#verify_clean Boundary.reorder
#verify_clean Boundary.weaken
#verify_clean weaken
#verify_clean sequential
#verify_clean reordered_return
#verify_clean enter
#verify_clean framed
#verify_clean framed_return
end FormalRV.QParamSpecSys.ReadyPortExecution
