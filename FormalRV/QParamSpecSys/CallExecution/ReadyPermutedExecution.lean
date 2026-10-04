import FormalRV.QParamSpecSys.CallExecution.ReadyExecutionTransport
import FormalRV.QParamSpecSys.CallLeases.LifetimePermutedInputs
import FormalRV.QParamSpecSys.CallLeases.LifetimeInputOrder

/-! Reuse a local execution at a different ordering of exactly the same borrowed ports.
The lifetime interpreter and its saved refinement proof provide the new ledger. Protected
input order is recovered structurally; neither the trace nor any loop is replayed. -/
namespace FormalRV.QParamSpecSys.ReadyPermutedExecution
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

def reorder {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs reference : List Key} {bound : Nat}
    (order : inputs.Perm reference)
    (saved : ExecutionComposition.Certificate timing env ops (initial reference)
      (Protocol.initial []) bound) :
    ExecutionComposition.Certificate timing env ops (initial inputs) (Protocol.initial []) bound
    where
  memoryAfter := (LifetimePermutedInputs.transport saved.lifetime order).ledger
  protocolAfter := saved.protocolAfter
  lifetime := (LifetimePermutedInputs.transport saved.lifetime order).executed
  protocol := saved.protocol
  peakBound := (LifetimePermutedInputs.exact_peak saved.lifetime order).le.trans saved.peakBound

theorem ready {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs reference : List Key} {bound finish : Nat}
    (order : inputs.Perm reference)
    (saved : ExecutionComposition.Certificate timing env ops (initial reference)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary reference finish bound saved.memoryAfter saved.protocolAfter)
    (privateOps : ∀ op ∈ ops, LifetimeInputOrder.privateOnly env inputs op) :
    ReadyBoundary inputs finish bound (reorder order saved).memoryAfter
      (reorder order saved).protocolAfter := by
  let moved := LifetimePermutedInputs.transport saved.lifetime order
  have returned : (moved.ledger.live.map Lease.key).Perm inputs := by
    rw [← returns.keys] at order
    exact moved.returned.trans order.symm
  refine ⟨?_, ?_, ?_, ?_, (reorder order saved).peakBound, returns.protocolClock⟩
  · apply LifetimeInputOrder.returned_order moved.executed privateOps _ returned
    simp [initial, List.map_map, Function.comp_def]
  · intro lease member
    exact returns.ready lease (moved.equivalent.live.mem_iff.mp member)
  · exact moved.equivalent.clock.trans_le returns.memoryClock
  · change inputs.length ≤ moved.ledger.peak
    rw [LifetimePermutedInputs.exact_peak saved.lifetime order, order.length_eq]
    exact returns.sane

theorem protocol_after {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs reference : List Key} {bound : Nat}
    (order : inputs.Perm reference)
    (saved : ExecutionComposition.Certificate timing env ops (initial reference)
      (Protocol.initial []) bound) :
    (reorder order saved).protocolAfter = saved.protocolAfter := rfl

attribute [irreducible] reorder

#verify_clean reorder
#verify_clean ready
#verify_clean protocol_after
end FormalRV.QParamSpecSys.ReadyPermutedExecution
