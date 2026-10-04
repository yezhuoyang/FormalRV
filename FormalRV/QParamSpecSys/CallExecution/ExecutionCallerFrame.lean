import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! Surround a saved execution with caller-owned live qubits and record history.
Disjointness is required for every touched quantum identity and every classical record.
Earlier route capabilities are retained exactly until the canonical operations invalidate
them. Historical peak allocations are retained even if those allocations have ended. -/
namespace FormalRV.QParamSpecSys.ExecutionCallerFrame
open FormalRV.System.SysProg
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}

def certificate (saved : ExecutionComposition.Certificate timing env ops memory protocol bound)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (quantum : LifetimeFraming.apart env foreign ops)
    (classical : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env history op) :
    ExecutionComposition.Certificate timing env ops
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign memory))
      (ProtocolFraming.framed history protocol) (max priorPeak (foreign.length + bound)) where
  memoryAfter := LifetimeFraming.remembering priorPeak
    (LifetimeFraming.framed foreign saved.memoryAfter)
  protocolAfter := ProtocolFraming.framed (ProtocolHistory.retained env ops history)
    saved.protocolAfter
  lifetime := LifetimeFraming.run_framed_with_history saved.lifetime quantum priorPeak
  protocol := ProtocolHistory.run_history saved.protocol classical
  peakBound := max_le_max (Nat.le_refl _) (Nat.add_le_add_left saved.peakBound foreign.length)

theorem live (saved : ExecutionComposition.Certificate timing env ops memory protocol bound)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (quantum : LifetimeFraming.apart env foreign ops)
    (classical : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env history op) :
    (certificate saved foreign history priorPeak quantum classical).memoryAfter.live =
      foreign ++ saved.memoryAfter.live := rfl

theorem records (saved : ExecutionComposition.Certificate timing env ops memory protocol bound)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (quantum : LifetimeFraming.apart env foreign ops)
    (classical : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env history op) :
    (certificate saved foreign history priorPeak quantum classical).protocolAfter.records =
      history.records ++ saved.protocolAfter.records := rfl

theorem complete (saved : ExecutionComposition.Certificate timing env ops memory protocol bound)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (quantum : LifetimeFraming.apart env foreign ops)
    (classical : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env history op) :
    Protocol.complete (certificate saved foreign history priorPeak quantum classical).protocolAfter =
      (Protocol.complete history && Protocol.complete saved.protocolAfter) :=
  ProtocolHistory.complete_history env ops history saved.protocolAfter

theorem ready (saved : ExecutionComposition.Certificate timing env ops memory protocol bound)
    (foreign : List Lifetimes.Lease) (history : Protocol.State) (priorPeak : Nat)
    (quantum : LifetimeFraming.apart env foreign ops)
    (classical : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env history op)
    {inputs : List Lifetimes.Key} {finish : Nat}
    (localReady : ClosedExecutionEpoch.ReadyBoundary inputs finish bound
      saved.memoryAfter saved.protocolAfter)
    (foreignReady : ∀ lease ∈ foreign, lease.busyUntil ≤ finish) :
    ClosedExecutionEpoch.ReadyBoundary (foreign.map Lifetimes.Lease.key ++ inputs) finish
      (max priorPeak (foreign.length + bound))
      (certificate saved foreign history priorPeak quantum classical).memoryAfter
      (certificate saved foreign history priorPeak quantum classical).protocolAfter := by
  refine ⟨?_, ?_, localReady.memoryClock, ?_, ?_, localReady.protocolClock⟩
  · simpa only [certificate, LifetimeFraming.remembering, LifetimeFraming.framed,
      List.map_append] using congrArg (foreign.map Lifetimes.Lease.key ++ ·) localReady.keys
  · intro lease member
    rcases List.mem_append.mp member with old | fresh
    · exact foreignReady lease old
    · exact localReady.ready lease fresh
  · simp only [List.length_append, List.length_map]
    exact (Nat.add_le_add_left localReady.sane foreign.length).trans (Nat.le_max_right _ _)
  · exact (certificate saved foreign history priorPeak quantum classical).peakBound

#verify_clean certificate
#verify_clean live
#verify_clean records
#verify_clean complete
#verify_clean ready
end FormalRV.QParamSpecSys.ExecutionCallerFrame
