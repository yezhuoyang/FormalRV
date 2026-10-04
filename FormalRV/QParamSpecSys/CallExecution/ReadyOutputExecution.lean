import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! A saved execution may return a different live interface, for example newly prepared
ancillas. Transfer it to the caller's ready input state using the canonical lifetime and
protocol transport rules. No caller re-executes the local implementation. -/
namespace FormalRV.QParamSpecSys.ReadyOutputExecution
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {inputs outputs : List Key} {bound period : Nat}

/-- Transfer both borrowed inputs and newly allocated live outputs to the caller. -/
theorem enter
    (saved : ExecutionComposition.Certificate timing env ops (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary outputs period bound saved.memoryAfter saved.protocolAfter)
    (nonempty : ops ≠ []) (epoch : Nat) {memory : Ledger} {protocol : Protocol.State}
    (before : ReadyBoundary inputs epoch bound memory protocol)
    (apart : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env protocol op) :
    ∃ result : ExecutionComposition.Certificate timing env
        (ops.map (ClockTranslation.operation env epoch)) memory protocol bound,
      ReadyBoundary outputs (period + epoch) bound result.memoryAfter result.protocolAfter ∧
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
  · rw [peak]; exact returns.sane.trans (Nat.le_max_right _ _)
  · exact Nat.add_le_add_right returns.protocolClock epoch

#verify_clean enter
end FormalRV.QParamSpecSys.ReadyOutputExecution
