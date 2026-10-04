import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! Repeat closed gadget families that produce fresh records. A local body is proved once for
each parameter instance. Entry reuses the canonical readiness and protocol-framing rules;
the caller retains every record, its payload and its decoding timestamp. Only the record-key
boundary invariant is composed. Neither the loop nor its combinations of guard choices are run.
-/
namespace FormalRV.QParamSpecSys.ClosedExecutionFamilies
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

def History (allowed : Protocol.RecordKey → Prop) (state : Protocol.State) : Prop :=
  ∀ record ∈ state.records, allowed record.key

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {inputs : List Key} {bound period : Nat}

/-- Extend the existing entry rule with an invariant on retained and newly produced records. -/
theorem enter_history
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : Boundary inputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (epoch : Nat) {memory : Ledger} {protocol : Protocol.State}
    (before : Boundary inputs epoch bound memory protocol)
    (apart : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env protocol op)
    (allowed : Protocol.RecordKey → Prop) (old : History allowed protocol)
    (new : History allowed saved.protocolAfter) :
    ∃ result : ExecutionComposition.Certificate timing env
        (ops.map (ClockTranslation.operation env epoch)) memory protocol bound,
      Boundary inputs (period + epoch) bound result.memoryAfter result.protocolAfter ∧
        History allowed result.protocolAfter := by
  obtain ⟨result, returned⟩ := ClosedExecutionEpoch.enter saved returns nonempty epoch before apart
  have localProtocol : Protocol.run timing env (ops.map (ClockTranslation.operation env epoch))
      ⟨[], [], epoch⟩ = some (ClockTranslation.protocol epoch saved.protocolAfter) := by
    have shifted := ClockTranslation.protocol_run timing env epoch ops (Protocol.initial [])
    rw [saved.protocol] at shifted
    simpa only [Protocol.initial, ClockTranslation.protocol, List.map_nil, Nat.zero_add,
      Option.map_some] using shifted
  have separated : ∀ op ∈ ops.map (ClockTranslation.operation env epoch),
      ProtocolHistory.RecordsSeparate env protocol op := by
    intro op member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    exact apart original found
  have framed := ProtocolHistory.run_empty_entry localProtocol separated
    (by intro empty; exact nonempty (List.map_eq_nil_iff.mp empty)) before.protocolClock
  have exactReturn := Option.some.inj (result.protocol.symm.trans framed)
  refine ⟨result, returned, ?_⟩
  rw [exactReturn]
  intro record member
  rcases List.mem_append.mp member with prior | fresh
  · exact old record prior
  · obtain ⟨original, found, rfl⟩ := List.mem_map.mp fresh
    exact new original found

/-- The family may change work, duration, private identities and record traffic. Each local
contract proves its own return; the invariant excludes collisions with the actual caller history.
The result includes zero iterations and arbitrarily many independently chosen local paths. -/
theorem iterations
    (boundary : Nat → Nat) (ordered : Monotone boundary) (bodies : Nat → List SysOp)
    (saved : ∀ i, ExecutionComposition.Certificate timing env (bodies i) (initial inputs)
      (Protocol.initial []) bound)
    (returns : ∀ i, Boundary inputs (boundary (i + 1) - boundary i) bound
      (saved i).memoryAfter (saved i).protocolAfter)
    (nonempty : ∀ i, bodies i ≠ [])
    (allowed : Nat → Protocol.RecordKey → Prop)
    (retained : ∀ i key, allowed i key → allowed (i + 1) key)
    (produced : ∀ i, History (allowed (i + 1)) (saved i).protocolAfter)
    (fresh : ∀ i op, op ∈ bodies i → ∀ key, allowed i key →
      key ∉ ProtocolFraming.traffic env op)
    (memory : Ledger) (protocol : Protocol.State)
    (before : Boundary inputs (boundary 0) bound memory protocol)
    (history : History (allowed 0) protocol) (n : Nat) :
    ∃ result : ExecutionComposition.Certificate timing env
        ((List.range n).flatMap (fun i ↦
          (bodies i).map (ClockTranslation.operation env (boundary i)))) memory protocol bound,
      Boundary inputs (boundary n) bound result.memoryAfter result.protocolAfter ∧
        History (allowed n) result.protocolAfter := by
  induction n with
  | zero => exact ⟨⟨memory, protocol, rfl, rfl, before.peak⟩, before, history⟩
  | succ n ih =>
      obtain ⟨first, entered, previous⟩ := ih
      have apart : ∀ op ∈ bodies n,
          ProtocolHistory.RecordsSeparate env first.protocolAfter op := by
        intro op member record present
        exact fresh n op member record.key (previous record present)
      have carried : History (allowed (n + 1)) first.protocolAfter :=
        fun record member ↦ retained n record.key (previous record member)
      obtain ⟨next, returned, records⟩ := enter_history (saved n) (returns n) (nonempty n)
        (boundary n) entered apart (allowed (n + 1)) carried (produced n)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨ExecutionComposition.sequential first next, ?_, records⟩
      have step := ordered (Nat.le_succ n)
      simpa only [Nat.sub_add_cancel step] using returned

#verify_clean enter_history
#verify_clean iterations
end FormalRV.QParamSpecSys.ClosedExecutionFamilies
