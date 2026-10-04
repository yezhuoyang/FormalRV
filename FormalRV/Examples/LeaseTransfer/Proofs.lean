import FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot
import FormalRV.QParamSpecSys.CallExecution.CallBorrowedView
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.CallLeases.CallLeaseRefinement

namespace FormalRV.Examples.LeaseTransfer
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace reversed_inputs
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/reversed_inputs.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 1300 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 3 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 2)
  (Lifetimes.initial (VerifiedResources.dataInputs 2))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 2)
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 3 ∧ storage.returned = 0 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 2 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 2 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 3 ∧ frame.localState.peak = 3 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 3
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 1200 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (2 + localOps.length) =
      certificate.execution.region.ops.take 2 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (2 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some result ∧ result.peak = 3 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix

theorem input_order_differs : actual.live.map Lifetimes.Lease.key ≠ inputs := by decide +kernel
#verify_clean input_order_differs
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

end reversed_inputs

namespace returned_ancilla
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/returned_ancilla.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 2 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 1)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 1)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ storage.returned = 1 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 1 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 1 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 2 ∧ frame.localState.peak = 2 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 2
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 1100 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (1 + localOps.length) =
      certificate.execution.region.ops.take 1 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (1 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some result ∧ result.peak = 2 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

end returned_ancilla

namespace returned_magic
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/returned_magic.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 6200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 1)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 1)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 4 ∧ storage.returned = 1 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 1 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 1 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 4 ∧ frame.localState.peak = 4 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 4
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 6100 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (1 + localOps.length) =
      certificate.execution.region.ops.take 1 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (1 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some result ∧ result.peak = 4 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

end returned_magic

namespace historical_peak
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/historical_peak.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 2200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 6 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 1100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 3)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 3)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 1100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ storage.returned = 1 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 3 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 3 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 6 ∧ frame.localState.peak = 2 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 2
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 2100 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (3 + localOps.length) =
      certificate.execution.region.ops.take 3 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (3 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some result ∧ result.peak = 6 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix

theorem history_belongs_to_caller : actual.peak = 6 ∧ referenceSnapshot.localState.peak = 2 ∧
    ¬actual.peak ≤ referenceSnapshot.summary.borrowed.length +
      referenceSnapshot.summary.privateSlots := by decide +kernel
#verify_clean history_belongs_to_caller
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

end historical_peak

namespace private_prefix
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/private_prefix.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1300 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 2)
  (Lifetimes.initial (VerifiedResources.dataInputs 2))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 2)
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 4 ∧ storage.returned = 1 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 2 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 2 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 4 ∧ frame.localState.peak = 4 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 4
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 1200 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (2 + localOps.length) =
      certificate.execution.region.ops.take 2 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (2 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some result ∧ result.peak = 4 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix

theorem input_order_differs : actual.live.map Lifetimes.Lease.key ≠ inputs := by decide +kernel
#verify_clean input_order_differs

def referencePrefix := (Lifetimes.run timing program.env (localOps.take 2)
  (Lifetimes.initial inputs)).get (by decide +kernel)
def physicalPrefix := (Lifetimes.run timing program.env (localOps.take 2) actual).get
  (by decide +kernel)

theorem private_leases_match_despite_borrowed_history :
    physicalPrefix.live ≠ referencePrefix.live ∧
    CallLifetimeContract.retained inputs physicalPrefix =
      CallLifetimeContract.retained inputs referencePrefix ∧
    (CallLifetimeContract.retained inputs physicalPrefix).length = 2 := by
  obtain ⟨ref, real, refRun, realRun, _, _, _, privateEq⟩ :=
    every_prefix (List.take_append_drop 2 localOps).symm
  have refEq : ref = referencePrefix := by
    apply Option.some.inj
    exact refRun.symm.trans (by decide +kernel)
  have realEq : real = physicalPrefix := by
    apply Option.some.inj
    exact realRun.symm.trans (by decide +kernel)
  subst ref
  subst real
  exact ⟨by decide +kernel, privateEq, by decide +kernel⟩

def gadget := (program.gadgets.find? (fun gadget ↦ gadget.name == "work")).get
  (by decide +kernel)
def localBlock := (SourceServices.compile timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) 64 [("q", 0), ("base", 0)] ["work"] 200
  gadget.body).get (by decide +kernel)
def localMemory :=
  (QParamSpecSys.CallMemory.certify timing program.env localBlock.actions inputs).get
  (by decide +kernel)
theorem same_exported_summary : SourceServices.memorySummary storage localMemory = exported := by
  decide +kernel

theorem every_actual_snapshot {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
      Lifetimes.run timing program.env front actual = some result ∧
      frame.frame = (2, exported) ∧ frame.localState.live = result.live := by
  obtain ⟨result, frame, ran, frameEq, liveEq⟩ := CallLeaseRefinement.actual_snapshot_prefix
    2 storage localMemory (by decide +kernel) actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition
  exact ⟨result, frame, ran, by simpa only [same_exported_summary] using frameEq, liveEq⟩

#verify_clean private_leases_match_despite_borrowed_history
#verify_clean same_exported_summary
#verify_clean every_actual_snapshot
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

theorem source_step_requirements {op : SysOp} (member : op ∈ localOps) :
    LifetimeFrame.opened program.env op ⊆ exported.privateKeys ∧
    List.Disjoint exported.borrowed (Lifetimes.releasedKeys program.env op) ∧
    op.startAt.toNs program.env + opHoldNsAt timing program.env op.kind ≤ exported.finish := by
  simpa only [same_exported_summary] using
    CallInternalSnapshot.source_step_obligations storage localMemory member
#verify_clean source_step_requirements

end private_prefix

namespace nested_transfer
sys_certify_scheduled_resources from "FormalRV/Examples/LeaseTransfer/nested_transfer.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1300 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 2 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops
def inputs := CallLifetimeContract.borrowed program.env localOps
def actual := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 1)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)

theorem caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 1)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some actual := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ storage.returned = 1 := by
  decide +kernel

theorem inputs_permuted : (actual.live.map Lifetimes.Lease.key).Perm inputs := by decide +kernel

theorem construction : ∃ result, Lifetimes.run timing program.env localOps actual = some result ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    (result.live.map Lifetimes.Lease.key).Perm (storage.ledger.live.map Lifetimes.Lease.key) ∧
    CallLifetimeContract.retained inputs result =
      CallLifetimeContract.retained inputs storage.ledger ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp} (partition : localOps = front ++ rest) :
    ∃ reference result,
      Lifetimes.run timing program.env front (Lifetimes.initial inputs) = some reference ∧
      Lifetimes.run timing program.env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ storage.budget.qubits ∧
      (result.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs reference :=
  storage.ready_prefix_unordered actual inputs_permuted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def referenceSnapshot := CallMemoryReturn.of_contract_finish 1 exported storage
  (by decide +kernel) (by decide +kernel)
theorem reference_finished : CallMemoryReturn.Finished referenceSnapshot :=
  CallMemoryReturn.of_contract_finish_finished 1 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem actual_return_frame :
    ∃ (result : Lifetimes.Ledger) (frame : CallMemoryRefinement.LocalSnapshot),
    Lifetimes.run timing program.env localOps actual = some result ∧
    frame.frame = referenceSnapshot.frame ∧ frame.localState.live = result.live ∧
    CallMemoryReturn.Finished frame ∧ result.peak = 2 ∧ frame.localState.peak = 2 := by
  obtain ⟨result, ran, peak, keys, privateEq, _⟩ := construction
  have privateMapped : CallLifetimeContract.retained referenceSnapshot.summary.borrowed result =
      CallLifetimeContract.retained referenceSnapshot.summary.borrowed
        referenceSnapshot.localState := by
    change CallLifetimeContract.retained exported.borrowed result =
      CallLifetimeContract.retained exported.borrowed storage.ledger
    have inputEq : exported.borrowed = inputs := by decide +kernel
    rw [inputEq]
    exact privateEq
  let frame := CallLeaseRefinement.rebase referenceSnapshot result keys privateMapped
  refine ⟨result, frame, ran, rfl, rfl,
    CallLeaseRefinement.rebase_finished referenceSnapshot result keys privateMapped
      reference_finished, peak.trans ?_, ?_⟩
  · decide +kernel
  · change storage.ledger.peak = 2
    decide +kernel

theorem actual_outputs_ready : ∃ result,
    Lifetimes.run timing program.env localOps actual = some result ∧
    ∀ lease ∈ CallLifetimeContract.retained inputs result,
      lease.busyUntil ≤ 1200 := by
  obtain ⟨result, ran, _, _, privateEq, _⟩ := construction
  refine ⟨result, ran, ?_⟩
  rw [privateEq]
  intro lease member
  exact storage.returned_ready (List.mem_filter.mp member).1

theorem source_prefix_equation :
    certificate.execution.region.ops.take (1 + localOps.length) =
      certificate.execution.region.ops.take 1 ++ localOps := by decide +kernel

theorem constructed_source_prefix : ∃ result,
    Lifetimes.run timing program.env
      (certificate.execution.region.ops.take (1 + localOps.length))
      (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some result ∧ result.peak = 2 := by
  obtain ⟨result, _, ran, _, _, _, peak, _⟩ := actual_return_frame
  refine ⟨result, ?_, peak⟩
  rw [source_prefix_equation, Lifetimes.run_append, caller_prefix, Option.bind_some]
  exact ran
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean inputs_permuted
#verify_clean construction
#verify_clean every_prefix
#verify_clean reference_finished
#verify_clean actual_return_frame
#verify_clean actual_outputs_ready
#verify_clean source_prefix_equation
#verify_clean constructed_source_prefix
theorem every_reserved_prefix_separated {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallMemorySeparation.prefix_separated source_services.memory partition
#verify_clean every_reserved_prefix_separated

theorem every_reserved_prefix_locked {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      CallBorrowedLocks.Locked middle ∧ CallMemorySeparation.Separated middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ source_services.memory.final.peak :=
  CallBorrowedLocks.prefix_locked source_services.memory partition
#verify_clean every_reserved_prefix_locked

end nested_transfer
end FormalRV.Examples.LeaseTransfer
