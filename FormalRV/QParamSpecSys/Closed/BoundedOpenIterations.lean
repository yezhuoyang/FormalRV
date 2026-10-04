import FormalRV.QParamSpecSys.Closed.OpenExecutionIterations

/-! Finite loops need local contracts only at legal iteration indices. This is the bounded
form of open-record composition, proved with the same canonical ready-entry rule. -/
namespace FormalRV.QParamSpecSys.BoundedOpenIterations
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

theorem iterations {timing : SysParams} {env : String → Nat} {inputs : List Key} {bound : Nat}
    (limit : Nat) (boundary : Nat → Nat) (ordered : Monotone boundary)
    (bodies : Nat → List SysOp)
    (saved : ∀ i, i < limit → ExecutionComposition.Certificate timing env (bodies i)
      (initial inputs) (Protocol.initial []) bound)
    (returns : ∀ i (legal : i < limit),
      ReadyBoundary inputs (boundary (i + 1) - boundary i) bound
        (saved i legal).memoryAfter (saved i legal).protocolAfter)
    (nonempty : ∀ i, i < limit → bodies i ≠ [])
    (memory : Ledger) (protocol : Protocol.State)
    (before : ReadyBoundary inputs (boundary 0) bound memory protocol)
    (priorFresh : ∀ i, i < limit → ∀ op ∈ bodies i, ∀ record ∈ protocol.records,
      record.key ∉ ProtocolFraming.traffic env op)
    (callsFresh : ∀ i (legalI : i < limit) j (legalJ : j < limit), j < i →
      ∀ op ∈ bodies i, ∀ record ∈ (saved j legalJ).protocolAfter.records,
        record.key ∉ ProtocolFraming.traffic env op) :
    ∀ n (legalN : n ≤ limit),
      ∃ result : ExecutionComposition.Certificate timing env
          ((List.range n).flatMap (fun i ↦
            (bodies i).map (ClockTranslation.operation env (boundary i)))) memory protocol bound,
        ReadyBoundary inputs (boundary n) bound result.memoryAfter result.protocolAfter ∧
          result.protocolAfter.records = protocol.records ++ (List.finRange n).flatMap
            (fun (i : Fin n) ↦ (ClockTranslation.protocol (boundary i.val)
              (saved i.val (i.isLt.trans_le legalN)).protocolAfter).records) := by
  intro n legalN
  induction n with
  | zero => exact ⟨⟨memory, protocol, rfl, rfl, before.peak⟩, before, by simp⟩
  | succ n ih =>
      have legal : n < limit := by omega
      obtain ⟨first, entered, records⟩ := ih (by omega)
      have apart : ∀ op ∈ bodies n,
          ProtocolHistory.RecordsSeparate env first.protocolAfter op := by
        intro op member record present
        rw [records] at present
        rcases List.mem_append.mp present with prior | produced
        · exact priorFresh n legal op member record prior
        · obtain ⟨j, _, found⟩ := List.mem_flatMap.mp produced
          obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp found
          exact callsFresh n legal j (by omega) j.isLt op member original localMember
      obtain ⟨next, returned, output⟩ :=
        enter_ready (saved n legal) (returns n legal) (nonempty n legal)
          (boundary n) entered apart
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨ExecutionComposition.sequential first next, ?_, ?_⟩
      · simpa only [Nat.sub_add_cancel (ordered (Nat.le_succ n))] using returned
      · change next.protocolAfter.records = _
        rw [output]
        change first.protocolAfter.records ++ _ = _
        rw [records, List.append_assoc]
        simp [List.finRange_succ_last, List.flatMap_map]

#verify_clean iterations
end FormalRV.QParamSpecSys.BoundedOpenIterations
