import FormalRV.QParamSpecSys.CallLeases.CallMemoryClock
import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! Shift the canonical local storage and opaque-memory contract together. The exact private
return leases, including their readiness times, follow the existing private-execution law.
No local interpreter is rerun and no nested call is replaced by primitive memory evidence.
-/
namespace FormalRV.QParamSpecSys.LocalContractClock
open FormalRV.System.SysProg Lifetimes CallLifetimeContract SourceServices CallContractAssembly
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}

theorem storage_outputs
    (saved : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (delta : Nat) :
    retained (localInputs env ops) (ClockLifetimeContract.shift saved delta).ledger =
      (retained (localInputs env ops) saved.ledger).map (ClockTranslation.lease delta) := by
  have reference : Lifetimes.run timing env
      ((CallLifetimeContract.ordered env ops).map (ClockTranslation.operation env delta))
      (ClockTranslation.memory delta (initial (localInputs env ops))) =
        some (ClockTranslation.memory delta saved.ledger) := by
    rw [ClockTranslation.memory_run]
    change (Lifetimes.run timing env (CallLifetimeContract.ordered env ops)
      (initial (CallLifetimeContract.borrowed env
        (CallLifetimeContract.ordered env ops)))).map _ = _
    rw [saved.lifetime]
    rfl
  have actual : Lifetimes.run timing env
      ((CallLifetimeContract.ordered env ops).map (ClockTranslation.operation env delta))
      (initial (localInputs env ops)) =
        some (ClockLifetimeContract.shift saved delta).ledger := by
    simpa only [ClockLifetimeContract.ordered, ClockLifetimeContract.borrowed] using
      (ClockLifetimeContract.shift saved delta).lifetime
  have empty : retained (localInputs env ops) (initial (localInputs env ops)) =
      retained (localInputs env ops)
        (ClockTranslation.memory delta (initial (localInputs env ops))) := by
    rw [CallEntryReadiness.initial_private_empty]
    symm
    apply LifetimeLeaseRefinement.initial_private_from_keys
    simpa only [ClockLifetimeContract.memory_keys, initial, List.map_map, Function.comp_def,
      List.map_id'] using List.Perm.refl (localInputs env ops)
  simpa only [retained, ClockTranslation.memory, List.filter_map, Function.comp_def,
    ClockTranslation.lease] using LifetimeLeaseRefinement.run_private_equal empty actual reference

noncomputable def memory
    (saved : CallMemory.Certificate timing env actions (localInputs env ops)) (delta : Nat) :
    CallMemory.Certificate timing env (actions.map (CallMemoryClock.action env delta))
      (localInputs env (ops.map (ClockTranslation.operation env delta))) where
  final := (CallMemoryClock.certificate saved delta).final
  executed := by rw [ClockLifetimeContract.local_inputs]
                 exact (CallMemoryClock.certificate saved delta).executed
  uniqueInputs := by rw [ClockLifetimeContract.local_inputs]; exact saved.uniqueInputs
  closed := (CallMemoryClock.certificate saved delta).closed

theorem memory_peak
    (saved : CallMemory.Certificate timing env actions (localInputs env ops)) (delta : Nat) :
    (memory saved delta).final.peak = saved.final.peak := CallMemoryClock.peak saved delta

theorem memory_keys
    (saved : CallMemory.Certificate timing env actions (localInputs env ops)) (delta : Nat) :
    (memory saved delta).final.outside.live.map Lease.key =
      saved.final.outside.live.map Lease.key := CallMemoryClock.returned_keys saved delta

noncomputable def shift
    (saved : LocalProof timing env fields name start finish ops actions) (delta : Nat) :
    LocalProof timing env fields name (start + delta) (finish + delta)
      (ops.map (ClockTranslation.operation env delta))
      (actions.map (CallMemoryClock.action env delta)) where
  storage := ClockLifetimeContract.shift saved.storage delta
  memory := memory saved.memory delta
  memoryBound := by rw [memory_peak]; exact saved.memoryBound
  physicalBound := by rw [memory_peak, ClockLifetimeContract.shift_peak]; exact saved.physicalBound
  returns := by rw [memory_keys, ClockLifetimeContract.shift_keys]; exact saved.returns

theorem summary
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (saved : CallMemory.Certificate timing env actions (localInputs env ops)) (delta : Nat) :
    memorySummary (ClockLifetimeContract.shift storage delta) (memory saved delta) =
      ClockTranslation.frameSummary delta (memorySummary storage saved) := by
  simp only [memorySummary, ClockLifetimeContract.local_inputs, memory_peak, storage_outputs,
    List.flatMap_map, LifetimeFrame.opened, ClockTranslation.allocation,
    ClockTranslation.workspace, ClockTranslation.frameSummary]
  rfl

#verify_clean storage_outputs
#verify_clean memory
#verify_clean memory_peak
#verify_clean memory_keys
#verify_clean shift
#verify_clean summary

end FormalRV.QParamSpecSys.LocalContractClock
