import FormalRV.Examples.GE2021PreparationShared.RetainedStorage
import FormalRV.Examples.GE2021PreparationShared.RetainedServices
import FormalRV.QParamSpecSys.Commands.GadgetTableExtension

/-! Link the public returning contract to its actual library definitions.
The wrapper changes neither child definitions nor the saved implementation.
Storage and service certificates are exposed here; sealing the separate public
record/routing contract and the enclosing GE2021 caller remains further work. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedBoundary
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput RetainedPreparation
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem helpers_unchanged : RetainedInput.program.gadgets =
    Input.program.gadgets ++ [RetainedInput.gadget] := by rfl

theorem lookups : GadgetTableExtension.Preserves Input.program.gadgets
    RetainedInput.program.gadgets := by
  intro name gadget found
  rw [helpers_unchanged, List.find?_append, found]
  rfl

theorem source : Expands RetainedInput.program.gadgets [] [] ["prepareYReturn"] 0
    RetainedInput.gadget.body ops := by
  rw [RetainedInput.exact_body]
  exact GadgetTableExtension.expands lookups
    (RetainedPreparation.source ["prepareYReturn"] (by decide))

theorem timed : ops.all (MachineContract.timed Input.timing env) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have all : op ∈ WholeSource.operations := partition ▸ List.mem_append_left _ member
  have saved := List.all_eq_true.mp WholeStatic.checked op all
  exact (Bool.and_eq_true_iff.mp saved).2

/-- Capacity changes reuse the saved implementation proof whenever its public
reservation fits. Changing instruction latencies still requires a new schedule. -/
theorem machine_admission (supply : MachineContract.Supply) (qubits : 1358 ≤ supply.qubits)
    (room : ∀ axis, RetainedServices.parent.profile.capacity axis ≤
      MachineContract.capacity supply axis) :
    MachineContract.check Input.timing env supply ledger.peak ops
      (VerifiedResources.factoryDemand []) = true :=
  GadgetServices.machine_check_of_reservations (block [] (by rfl)).groups
    (List.Perm.of_eq (exact_ops [] (by rfl)).symm) supply
    (fun axis time ↦ (RetainedServices.profile_bound axis time).trans (room axis))
    ledger.peak (physical_peak.trans qubits) timed

theorem actual_machine : MachineContract.check Input.timing env Input.supply ledger.peak ops
    (VerifiedResources.factoryDemand []) = true :=
  machine_admission Input.supply (by decide) (by intro axis; cases axis <;> decide)

/-- The lower-bound schedule class has an actual admitted member returning the
promised ports. Both inequalities concern the same saved implementation. -/
theorem realized_lower : 729 ≤ ledger.peak ∧
    9743500 ≤ TextResourceAudit.completionNs Input.timing env ops :=
  RetainedStorage.every_schedule (List.Perm.refl _) lifetime ports actual_machine

/-- The human-visible resource and ownership clauses are tied to an exact body
in the parsed wrapper library, using saved executions and all six service axes. -/
theorem resource_contract :
    RetainedInput.machineFields = Input.machineFields ∧
    Expands RetainedInput.program.gadgets [] [] ["prepareYReturn"] 0
      RetainedInput.gadget.body ops ∧
    GadgetInterfaceSpec.Matches RetainedInput.declaration env
      (SourceServices.memorySummary RetainedStorage.storage RetainedStorage.proof.memory) ∧
    RetainedStorage.storage.ledger.live.length = 729 ∧
    RetainedStorage.proof.memory.final.peak = 1358 ∧
    (∀ lease ∈ RetainedStorage.storage.ledger.live, lease.busyUntil ≤ 11396320) ∧
    (∀ axis time, GadgetServices.load (block [] (by rfl)).groups axis time ≤
      RetainedServices.parent.profile.capacity axis) ∧
    TextResourceAudit.completionNs Input.timing env ops ≤ 11396320 :=
  ⟨RetainedInput.same_machine, source, RetainedStorage.public_memory,
    returned_count, RetainedStorage.reserved_exact, ready, RetainedServices.profile_bound, upper⟩

#verify_clean helpers_unchanged
#verify_clean lookups
#verify_clean source
#verify_clean timed
#verify_clean machine_admission
#verify_clean actual_machine
#verify_clean realized_lower
#verify_clean resource_contract
end FormalRV.Examples.GE2021PreparationShared.RetainedBoundary
