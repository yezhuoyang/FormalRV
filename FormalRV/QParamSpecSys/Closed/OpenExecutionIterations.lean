import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! Repeat local extraction executions without completing their syndrome protocol prematurely.
The result retains the exact records and timestamps of every call for a subsequent batch decoder.
Only local executions and record separation are premises; the loop is proved by induction.
Service capacity, source ownership and global SSA remain separate admission obligations. -/
namespace FormalRV.QParamSpecSys.OpenExecutionIterations
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

/-- Open-return calls compose at ready boundaries. Earlier syndrome records cannot disappear,
and their timestamps are precisely the local timestamps translated by the call entry time. -/
theorem iterations {timing : SysParams} {env : String → Nat} {inputs : List Key} {bound : Nat}
    (boundary : Nat → Nat) (ordered : Monotone boundary) (bodies : Nat → List SysOp)
    (saved : ∀ i, ExecutionComposition.Certificate timing env (bodies i) (initial inputs)
      (Protocol.initial []) bound)
    (returns : ∀ i, ReadyBoundary inputs (boundary (i + 1) - boundary i) bound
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
          (ClockTranslation.protocol (boundary i) (saved i).protocolAfter).records) := by
  induction n with
  | zero =>
      exact ⟨⟨memory, protocol, rfl, rfl, before.peak⟩, before, by simp⟩
  | succ n ih =>
      obtain ⟨first, entered, records⟩ := ih
      have apart : ∀ op ∈ bodies n,
          ProtocolHistory.RecordsSeparate env first.protocolAfter op := by
        intro op member record present
        rw [records] at present
        rcases List.mem_append.mp present with prior | produced
        · exact priorFresh n op member record prior
        · obtain ⟨j, earlier, found⟩ := List.mem_flatMap.mp produced
          obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp found
          exact callsFresh n j (List.mem_range.mp earlier) op member original localMember
      obtain ⟨next, returned, output⟩ :=
        enter_ready (saved n) (returns n) (nonempty n) (boundary n) entered apart
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨ExecutionComposition.sequential first next, ?_, ?_⟩
      · simpa only [Nat.sub_add_cancel (ordered (Nat.le_succ n))] using returned
      · change next.protocolAfter.records = _
        rw [output]
        change first.protocolAfter.records ++ _ = _
        rw [records, List.append_assoc]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

#verify_clean iterations
end FormalRV.QParamSpecSys.OpenExecutionIterations
