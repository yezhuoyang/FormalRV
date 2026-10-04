import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanClock
import FormalRV.QParamSpecSys.Execution.LifetimeReadyReference
import FormalRV.QParamSpecSys.CallMemory.LocalCallContract

/-! Move a proved local storage contract to a later entry time without replaying its body.
Canonical local inputs start ready at zero even when the translated reference has readiness
at the new epoch. The existing readiness equivalence supplies the actual run. Exact peak,
borrowed identities, private-return count and return readiness all remain explicit. -/
namespace FormalRV.QParamSpecSys.ClockLifetimeContract
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem ordered (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    CallLifetimeContract.ordered env (ops.map (ClockTranslation.operation env delta)) =
      (CallLifetimeContract.ordered env ops).map (ClockTranslation.operation env delta) :=
  MixedPlanClock.physical_order env delta ops

theorem borrowed (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    CallLifetimeContract.borrowed env (ops.map (ClockTranslation.operation env delta)) =
      CallLifetimeContract.borrowed env ops := by
  simp only [CallLifetimeContract.borrowed, List.foldl_map,
    LifetimeFrame.opened, ClockTranslation.allocation, ClockTranslation.workspace,
    ClockTranslation.used, ClockTranslation.released]

theorem local_inputs (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    SourceServices.localInputs env (ops.map (ClockTranslation.operation env delta)) =
      SourceServices.localInputs env ops := by
  simp only [SourceServices.localInputs, ordered, borrowed]

theorem memory_keys (delta : Nat) (ledger : Ledger) :
    (ClockTranslation.memory delta ledger).live.map Lease.key = ledger.live.map Lease.key := by
  simp only [ClockTranslation.memory, List.map_map, Function.comp_def, ClockTranslation.lease]

theorem initial_normalization (delta : Nat) (inputs : List Key) :
    LifetimeReadiness.normalize delta (initial inputs) =
      LifetimeReadiness.normalize delta (ClockTranslation.memory delta (initial inputs)) := by
  simp only [LifetimeReadiness.normalize, ClockTranslation.memory, initial,
    List.map_map, Function.comp_def, ClockTranslation.lease, Nat.zero_add, max_self, max_eq_left
    (Nat.zero_le delta)]

theorem run_translated {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs : List Key} {final : Ledger} (ran : run timing env ops (initial inputs) = some final)
    (delta : Nat) : ∃ actual,
    run timing env (ops.map (ClockTranslation.operation env delta)) (initial inputs) = some actual ∧
    LifetimeReadiness.normalize delta actual =
      LifetimeReadiness.normalize delta (ClockTranslation.memory delta final) ∧
    actual.peak = final.peak ∧ actual.live.map Lease.key = final.live.map Lease.key := by
  have translated : run timing env (ops.map (ClockTranslation.operation env delta))
      (ClockTranslation.memory delta (initial inputs)) = some (ClockTranslation.memory delta final) := by
    rw [ClockTranslation.memory_run, ran]
    rfl
  obtain ⟨actual, executed, same⟩ := LifetimeReadiness.run_of_normalize translated (by
      intro op member
      obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_add_left _ _) (initial_normalization delta inputs)
  refine ⟨actual, executed, same, ?_, ?_⟩
  · have peak := LifetimeReadiness.normalized_peak same
    exact peak
  · exact (LifetimeReadiness.normalized_keys same).trans (memory_keys delta final)

theorem retained_length (inputs : List Key) {left right : Ledger}
    (keys : left.live.map Lease.key = right.live.map Lease.key) :
    (retained inputs left).length = (retained inputs right).length := by
  have filtered := congrArg (List.filter (fun key ↦ !inputs.contains key)) keys
  have equal : (retained inputs left).map Lease.key = (retained inputs right).map Lease.key := by
    simpa only [retained, List.filter_map, Function.comp_def] using filtered
  simpa only [List.length_map] using congrArg List.length equal

theorem preserves (env : String → Nat) (delta : Nat) (inputs : List Key)
    (ops : List SysOp) {left right : Ledger}
    (keys : left.live.map Lease.key = right.live.map Lease.key) :
    preservesInputs env inputs (ops.map (ClockTranslation.operation env delta)) left =
      preservesInputs env inputs ops right := by
  have contains (key : Key) : left.live.any (fun lease ↦ lease.key == key) =
      right.live.any (fun lease ↦ lease.key == key) := by
    simpa only [List.any_map, Function.comp_def] using
      congrArg (fun values ↦ values.any (fun value ↦ value == key)) keys
  simp only [preservesInputs, List.all_map, Function.comp_def, ClockTranslation.released, contains]

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp}

noncomputable def shift
    (source : CallLifetimeContract.Certificate timing env fields name start finish ops) (delta : Nat) :
    CallLifetimeContract.Certificate timing env fields name (start + delta) (finish + delta)
      (ops.map (ClockTranslation.operation env delta)) := by
  let actual := Classical.choose (run_translated source.lifetime delta)
  have result := Classical.choose_spec (run_translated source.lifetime delta)
  refine { source with
    ledger := actual
    lifetime := ?_
    inputsUnique := ?_
    peakBound := ?_
    interval := Nat.add_le_add_right source.interval delta
    runtimeBound := ?_
    windows := ?_
    inputsPreserved := ?_
    returnedCount := ?_
    returnReady := ?_ }
  · rw [ordered, borrowed]
    exact result.1
  · rw [ordered, borrowed]
    exact source.inputsUnique
  · exact result.2.2.1.le.trans source.peakBound
  · simpa only [Nat.add_sub_add_right] using source.runtimeBound
  · rw [ordered]
    apply List.all_eq_true.mpr
    intro moved member
    obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
    have window := of_decide_eq_true (List.all_eq_true.mp source.windows op present)
    change decide (start + delta ≤ op.startAt.toNs env + delta ∧
      op.startAt.toNs env + delta + opHoldNsAt timing env op.kind ≤ finish + delta) = true
    apply decide_eq_true
    omega
  · rw [ordered, borrowed, preserves env delta _ _ result.2.2.2]
    exact source.inputsPreserved
  · rw [ordered, borrowed, retained_length _ result.2.2.2]
    exact source.returnedCount
  · apply List.all_eq_true.mpr
    intro item member
    apply decide_eq_true
    apply LifetimeReadyReference.normalized_ready result.2.1 (Nat.le_add_left _ _) _ item member
    intro lease present
    obtain ⟨original, old, rfl⟩ := List.mem_map.mp present
    exact Nat.add_le_add_right (of_decide_eq_true
      (List.all_eq_true.mp source.returnReady original old)) delta

theorem shift_peak (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (delta : Nat) : (shift source delta).ledger.peak = source.ledger.peak :=
  (Classical.choose_spec (run_translated source.lifetime delta)).2.2.1

theorem shift_keys (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (delta : Nat) : (shift source delta).ledger.live.map Lease.key = source.ledger.live.map Lease.key :=
  (Classical.choose_spec (run_translated source.lifetime delta)).2.2.2

#verify_clean ordered
#verify_clean borrowed
#verify_clean local_inputs
#verify_clean memory_keys
#verify_clean initial_normalization
#verify_clean run_translated
#verify_clean retained_length
#verify_clean preserves
#verify_clean shift
#verify_clean shift_peak
#verify_clean shift_keys
end FormalRV.QParamSpecSys.ClockLifetimeContract
