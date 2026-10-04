import FormalRV.QParamSpecSys.CallExecution.ReadyPortExecution
import FormalRV.QParamSpecSys.Normalization.NormalizedExecution

/-! One call rule for relocated, framed, source-linked implementations. The implementation
proves its execution once; a caller supplies only ready ports and disjoint resource identities.
The exact old record prefix and historical peak survive. Returned ancillas stay explicit. -/
namespace FormalRV.QParamSpecSys.ReadyCallTransport
open FormalRV.System.SysProg Lifetimes IdentityTransport ClosedExecutionEpoch
set_option autoImplicit false

/-- Normalization preserves the saved endpoints, including pending records and live outputs. -/
def normalize {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {memory : Ledger} {history : Protocol.State} {bound : Nat}
    (saved : ExecutionComposition.Certificate timing env ops memory history bound) :
    ExecutionComposition.Certificate timing env (NormalizedExecution.operations env ops)
      memory history bound where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := (NormalizedExecution.memory_run timing env ops memory).trans saved.lifetime
  protocol := (NormalizedExecution.protocol_run timing env ops history).trans saved.protocol
  peakBound := saved.peakBound

theorem renamed_ports {timing : SysParams} {fromEnv toEnv : String → Nat}
    {sources targets : List SysOp} {inputs outputs : List Key} {bound period : Nat}
    (mapping : Renaming) (images : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets)
    (saved : ExecutionComposition.Certificate timing fromEnv sources (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyPortExecution.Boundary outputs period bound
      saved.memoryAfter saved.protocolAfter) :
    ReadyPortExecution.Boundary (outputs.map mapping.qubit) period bound
      (ReadyExecutionTransport.rename mapping images saved).memoryAfter
      (ReadyExecutionTransport.rename mapping images saved).protocolAfter := by
  refine ⟨⟨rfl, ?_, returns.ready.memoryClock, ?_, returns.ready.peak,
    returns.ready.protocolClock⟩, ?_⟩
  · intro item member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    exact returns.ready.ready original found
  · simpa only [ReadyExecutionTransport.rename, memory, List.length_map]
      using returns.ready.sane
  · simpa only [ReadyExecutionTransport.rename, memory, List.map_map, Function.comp_def,
      lease] using returns.ports.map mapping.qubit

/-- Relocate once, frame untouched residents, enter from the actual caller state, and restore
the source syntax. Neither the caller nor this rule evaluates the implementation again. -/
theorem enter {timing : SysParams} {fromEnv toEnv : String → Nat}
    {sources targets actual : List SysOp} {inputs outputs : List Key} {bound period : Nat}
    (mapping : Renaming) (images : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets)
    (saved : ExecutionComposition.Certificate timing fromEnv sources (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyPortExecution.Boundary outputs period bound
      saved.memoryAfter saved.protocolAfter)
    (nonempty : targets ≠ []) (foreign : List Key) (epoch : Nat)
    (coordinates : NormalizedExecution.operations toEnv actual =
      targets.map (ClockTranslation.operation toEnv epoch))
    (apart : LifetimeFraming.apart toEnv (initial foreign).live targets)
    {beforeMemory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (foreign ++ inputs.map mapping.qubit) epoch
      (foreign.length + bound) beforeMemory history)
    (records : ∀ op ∈ targets, ProtocolHistory.RecordsSeparate toEnv history op) :
    ∃ result : ExecutionComposition.Certificate timing toEnv actual beforeMemory history
        (foreign.length + bound),
      ReadyPortExecution.Boundary (foreign ++ outputs.map mapping.qubit) (period + epoch)
        (foreign.length + bound) result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = history.records ++
        (ClockTranslation.protocol epoch (protocol mapping saved.protocolAfter)).records ∧
      Protocol.complete result.protocolAfter =
        (Protocol.complete history && Protocol.complete saved.protocolAfter) := by
  let moved := ReadyExecutionTransport.rename mapping images saved
  have movedReturn := renamed_ports mapping images saved returns
  let framed := ReadyPortExecution.framed moved foreign apart
  have framedReturn := ReadyPortExecution.framed_return moved movedReturn.ready foreign apart
  obtain ⟨called, returned, exactProtocol⟩ := ReadyPortExecution.enter framed framedReturn
    nonempty epoch before records
  let result := NormalizedExecution.of_equal coordinates called
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    exact returned.reorder (movedReturn.ports.append_left foreign)
  · rw [NormalizedExecution.protocol_after, exactProtocol]
    rfl
  · rw [NormalizedExecution.protocol_after, exactProtocol,
      ProtocolHistory.complete_history, ClockTranslation.protocol_complete]
    change (Protocol.complete history &&
      Protocol.complete (protocol mapping saved.protocolAfter)) = _
    rw [protocol_complete]

#verify_clean normalize
#verify_clean renamed_ports
#verify_clean enter
end FormalRV.QParamSpecSys.ReadyCallTransport
