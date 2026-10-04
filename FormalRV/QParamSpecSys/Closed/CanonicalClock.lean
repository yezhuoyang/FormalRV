import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.Execution.ProtocolHistory
import FormalRV.QParamSpecSys.Instrument.SystemPathClock

/-! Move saved whole-region execution from the canonical initial state. The existing
earlier-clock rule handles the first protocol instruction; the empty trace retains its
actual initial clock. No record, route, allocation or decoding premise is invented.
-/
namespace FormalRV.QParamSpecSys.CanonicalClock

open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false

theorem protocol_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {final : Protocol.State}
    (saved : Protocol.run timing env ops (Protocol.initial []) = some final) (delta : Nat) :
    ∃ actual, Protocol.run timing env (ops.map (ClockTranslation.operation env delta))
      (Protocol.initial []) = some actual ∧
      actual.records = (ClockTranslation.protocol delta final).records ∧
      actual.routes = (ClockTranslation.protocol delta final).routes := by
  cases ops with
  | nil =>
      cases Option.some.inj saved
      exact ⟨Protocol.initial [], rfl, rfl, rfl⟩
  | cons op rest =>
      have translated : Protocol.run timing env
          ((op :: rest).map (ClockTranslation.operation env delta))
          (ClockTranslation.protocol delta (Protocol.initial [])) =
          some (ClockTranslation.protocol delta final) := by
        rw [ClockTranslation.protocol_run, saved]
        rfl
      exact ⟨ClockTranslation.protocol delta final,
        ProtocolHistory.run_earlier_clock 0 translated (by simp) (Nat.zero_le _), rfl, rfl⟩

variable {timing : SysParams} {env : String → Nat} {ops : List SysOp}
  {inputs : List Lifetimes.Key} {bound : Nat}

noncomputable def execution
    (saved : ExecutionComposition.Certificate timing env ops (Lifetimes.initial inputs)
      (Protocol.initial []) bound) (delta : Nat) :
    ExecutionComposition.Certificate timing env (ops.map (ClockTranslation.operation env delta))
      (Lifetimes.initial inputs) (Protocol.initial []) bound where
  memoryAfter := Classical.choose (ClockLifetimeContract.run_translated saved.lifetime delta)
  protocolAfter := Classical.choose (protocol_run saved.protocol delta)
  lifetime := (Classical.choose_spec
    (ClockLifetimeContract.run_translated saved.lifetime delta)).1
  protocol := (Classical.choose_spec (protocol_run saved.protocol delta)).1
  peakBound := (Classical.choose_spec
    (ClockLifetimeContract.run_translated saved.lifetime delta)).2.2.1.le.trans saved.peakBound

theorem peak
    (saved : ExecutionComposition.Certificate timing env ops (Lifetimes.initial inputs)
      (Protocol.initial []) bound) (delta : Nat) :
    (execution saved delta).memoryAfter.peak = saved.memoryAfter.peak :=
  (Classical.choose_spec (ClockLifetimeContract.run_translated saved.lifetime delta)).2.2.1

theorem returned_keys
    (saved : ExecutionComposition.Certificate timing env ops (Lifetimes.initial inputs)
      (Protocol.initial []) bound) (delta : Nat) :
    (execution saved delta).memoryAfter.live.map Lifetimes.Lease.key =
      saved.memoryAfter.live.map Lifetimes.Lease.key :=
  (Classical.choose_spec (ClockLifetimeContract.run_translated saved.lifetime delta)).2.2.2

theorem closed
    (saved : ExecutionComposition.Certificate timing env ops (Lifetimes.initial inputs)
      (Protocol.initial []) bound) (delta : Nat) :
    VerifiedResources.closed (execution saved delta).memoryAfter =
      VerifiedResources.closed saved.memoryAfter := by
  have keys := congrArg (fun keys ↦ keys.all (fun key ↦ key.1 == .data))
    (returned_keys saved delta)
  simpa only [VerifiedResources.closed, List.all_map, Function.comp_def] using keys

theorem complete
    (saved : ExecutionComposition.Certificate timing env ops (Lifetimes.initial inputs)
      (Protocol.initial []) bound) (delta : Nat) :
    Protocol.complete (execution saved delta).protocolAfter =
      Protocol.complete saved.protocolAfter := by
  have records := (Classical.choose_spec (protocol_run saved.protocol delta)).2.1
  change Protocol.complete (Classical.choose (protocol_run saved.protocol delta)) = _
  unfold Protocol.complete
  rw [records]
  exact ClockTranslation.protocol_complete delta saved.protocolAfter

noncomputable def state {trace : List Event}
    (saved : LocalImplementation timing env (Lifetimes.initial inputs) (Protocol.initial [])
      bound trace) (delta : Nat) :
    LocalImplementation timing env (Lifetimes.initial inputs) (Protocol.initial []) bound
      (trace.map (SystemPathClock.event delta)) where
  ops := saved.ops.map (ClockTranslation.operation env delta)
  reifies := SystemPathClock.reifies_shift saved.reifies env delta
  execution := execution saved.execution delta

theorem primitive_checks (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (delta : Nat) (op : SysOp) :
    VerifiedResources.supported env (ClockTranslation.operation env delta op) =
      VerifiedResources.supported env op ∧
    VerifiedResources.factoryFits timing env factories (ClockTranslation.operation env delta op) =
      VerifiedResources.factoryFits timing env factories op ∧
    MachineContract.timed timing env (ClockTranslation.operation env delta op) =
      MachineContract.timed timing env op := ⟨rfl, rfl, rfl⟩

#verify_clean protocol_run
#verify_clean execution
#verify_clean peak
#verify_clean returned_keys
#verify_clean closed
#verify_clean complete
#verify_clean state
#verify_clean primitive_checks

end FormalRV.QParamSpecSys.CanonicalClock
