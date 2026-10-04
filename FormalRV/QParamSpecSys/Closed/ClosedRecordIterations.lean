import FormalRV.QParamSpecSys.Closed.OpenExecutionIterations

/-! Iterate gadgets that discharge their own records while preserving the caller's pending
records. Completion of a local maintenance gadget does not imply completion of its caller.
Fresh identities are required even for decoded records; the existing interpreter retains them.
This is a corollary of the canonical open-iteration rule, not another execution semantics. -/
namespace FormalRV.QParamSpecSys.ClosedRecordIterations
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

theorem iterations {timing : SysParams} {env : String → Nat} {inputs : List Key} {bound : Nat}
    (boundary : Nat → Nat) (ordered : Monotone boundary) (bodies : Nat → List SysOp)
    (saved : ∀ i, ExecutionComposition.Certificate timing env (bodies i) (initial inputs)
      (Protocol.initial []) bound)
    (returns : ∀ i, Boundary inputs (boundary (i + 1) - boundary i) bound
      (saved i).memoryAfter (saved i).protocolAfter)
    (nonempty : ∀ i, bodies i ≠ [])
    (memory : Ledger) (protocol : Protocol.State)
    (before : ReadyBoundary inputs (boundary 0) bound memory protocol)
    (priorFresh : ∀ i op, op ∈ bodies i → ∀ record ∈ protocol.records,
      record.key ∉ ProtocolFraming.traffic env op)
    (callsFresh : ∀ i j, j < i → ∀ op, op ∈ bodies i →
      ∀ record ∈ (saved j).protocolAfter.records,
        record.key ∉ ProtocolFraming.traffic env op)
    (n : Nat) :
    ∃ result : ExecutionComposition.Certificate timing env
        ((List.range n).flatMap (fun i ↦
          (bodies i).map (ClockTranslation.operation env (boundary i)))) memory protocol bound,
      ReadyBoundary inputs (boundary n) bound result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = protocol.records ++ (List.range n).flatMap (fun i ↦
        (ClockTranslation.protocol (boundary i) (saved i).protocolAfter).records) ∧
      Protocol.complete result.protocolAfter = Protocol.complete protocol := by
  obtain ⟨result, ready, records⟩ := OpenExecutionIterations.iterations boundary ordered bodies
    saved (fun i ↦ (returns i).readyOnly) nonempty memory protocol before priorFresh callsFresh n
  refine ⟨result, ready, records, ?_⟩
  have completed : ∀ i, Protocol.complete
      (ClockTranslation.protocol (boundary i) (saved i).protocolAfter) = true := by
    intro i
    rw [ClockTranslation.protocol_complete]
    exact (returns i).complete
  have allNew : ((List.range n).flatMap (fun i ↦
      (ClockTranslation.protocol (boundary i) (saved i).protocolAfter).records)).all
        (fun record ↦ record.key.1 != CReg.syndrome || record.decodedAt.isSome) = true := by
    apply List.all_eq_true.mpr
    intro record member
    obtain ⟨i, _, present⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (completed i) record present
  unfold Protocol.complete
  rw [records, List.all_append, allNew, Bool.and_true]

#verify_clean iterations
end FormalRV.QParamSpecSys.ClosedRecordIterations
