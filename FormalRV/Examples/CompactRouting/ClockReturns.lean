import FormalRV.Examples.CallStorage.Proofs
import FormalRV.QParamSpecSys.CallContracts.SourceServicesClock
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport

/-! Saved nested-source and private-return examples exercise the same clock rule used by loops.
The returned ancilla and magic-state leases retain their exact readiness times after any shift.
-/
namespace FormalRV.Examples.CompactRouting.ClockReturns
open QParamSpecSys FormalRV.System.SysProg Lifetimes CallStorage
set_option maxRecDepth 10000

noncomputable def nested (delta : Nat) :=
  SourceServicesClock.block nested_return.source_services.block delta

theorem nested_memory (delta : Nat) :
    ∃ checked : CallMemory.Certificate nested_return.timing nested_return.program.env
      (nested delta).actions [], checked.final.peak = 1 := by
  let checked := CallMemoryClock.certificate nested_return.source_services.memory delta
  refine ⟨checked, ?_⟩
  rw [CallMemoryClock.peak]
  decide +kernel

theorem nested_services (delta : Nat) :
    ReservationAdmission.fits (nested delta).groups
      (MachineContract.capacity nested_return.supply) = true := by
  change ReservationAdmission.fits
    (nested_return.source_services.block.groups.map (ClockTranslation.group delta)) _ = true
  rw [GuardedBoundaryClock.fits]
  exact nested_return.source_services.accepted

theorem ancilla_return (delta : Nat) :
    CallLifetimeContract.retained []
      (ClockLifetimeContract.shift returned_ancilla.storage delta).ledger =
        [⟨⟨.anc, 0⟩, 1000 + delta⟩] := by
  exact (LocalContractClock.storage_outputs returned_ancilla.storage delta).trans rfl

theorem magic_return (delta : Nat) :
    CallLifetimeContract.retained []
      (ClockLifetimeContract.shift returned_magic.storage delta).ledger =
        [⟨⟨.anc, 0⟩, 6000 + delta⟩] := by
  exact (LocalContractClock.storage_outputs returned_magic.storage delta).trans rfl

theorem nested_completion (delta : Nat) :
    SourceCompletion.check nested_return.timing nested_return.program.gadgets
      nested_return.program.witness nested_return.specFields nested_return.source_completion.fuel
      [] [] (0 + delta) nested_return.program.body (1100 + delta) = true := by
  rw [SourceCompletionTransport.shift]
  exact nested_return.source_completion.accepted

#verify_clean nested
#verify_clean nested_memory
#verify_clean nested_services
#verify_clean ancilla_return
#verify_clean magic_return
#verify_clean nested_completion

end FormalRV.Examples.CompactRouting.ClockReturns
