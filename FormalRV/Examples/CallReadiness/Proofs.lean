import FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot
import FormalRV.QParamSpecSys.CallExecution.CallBorrowedView
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.CallLeases.CallEntryReadiness
import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving

namespace FormalRV.Examples.CallReadiness
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace zero_entry
sys_certify_scheduled_resources from "FormalRV/Examples/CallReadiness/zero_entry.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1100 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 2 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def before := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 0)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)
def actual : Lifetimes.Ledger := before

theorem actual_caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 0)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some before := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ actual.peak = 1 := by
  decide +kernel

theorem execution_from_history : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧
    LifetimeReadiness.normalize 0 result = LifetimeReadiness.normalize 0
      (LifetimeFraming.remembering actual.peak storage.ledger) ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest) :
    ∃ middle, Lifetimes.run timing program.env front actual = some middle ∧
      middle.peak ≤ max actual.peak storage.budget.qubits :=
  storage.ready_prefix actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

theorem real_input_readiness : ∀ lease ∈ actual.live, lease.busyUntil ≤ 0 := by
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean actual_caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean execution_from_history
#verify_clean every_prefix
#verify_clean real_input_readiness

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 0)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1))).get
    (by decide +kernel)
def entrySnapshot : CallMemoryReturn.ReadySnapshot beforeEntry before :=
  ⟨[], by decide +kernel, before.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
def afterEntry := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 0 exported)).get (by decide +kernel)

theorem entry_admitted : QParamSpecSys.CallMemory.step timing program.env beforeEntry
    (.enter 0 exported) = some afterEntry := by decide +kernel

theorem entry_implies_physical_readiness : ∀ key ∈ exported.borrowed,
    Lifetimes.available before exported.start key = true :=
  CallEntryReadiness.entry_physical_ready entrySnapshot (by decide +kernel) entry_admitted

def introduced := CallEntryReadiness.initialSnapshot 0 exported (by decide +kernel)
def entryOwnership : CallMemoryReturn.ReadySnapshot afterEntry before :=
  CallEntryReadiness.enter entrySnapshot introduced
    (CallEntryReadiness.initialSnapshot_empty 0 exported (by decide +kernel))
    (by decide +kernel) entry_admitted

#verify_clean entryOwnership
#verify_clean entrySnapshot
#verify_clean entry_admitted
#verify_clean entry_implies_physical_readiness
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

theorem separated_before_entry : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated (VerifiedResources.dataInputs 1) (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 0)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1)) = some beforeEntry by
        decide +kernel)

theorem actual_entry_view : ∃ callee : CallMemoryRefinement.LocalSnapshot,
    callee.frame = (0, exported) ∧
    callee.localState.live = entrySnapshot.outside.filter
      (fun lease ↦ exported.borrowed.contains lease.key) ∧
    callee.localState.lastStart = before.lastStart ∧
    CallBorrowedView.Agrees entrySnapshot.outside callee ∧ CallBorrowedView.CoversPrivate callee ∧
    CallMemoryReturn.privateLeases callee = [] ∧
    (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ exported.start) :=
  CallBorrowedView.entry_view entrySnapshot separated_before_entry entry_admitted
#verify_clean separated_before_entry
#verify_clean actual_entry_view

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

end zero_entry

namespace after_gate
sys_certify_scheduled_resources from "FormalRV/Examples/CallReadiness/after_gate.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 2 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def before := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 1)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)
def actual : Lifetimes.Ledger := before

theorem actual_caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 1)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some before := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ actual.peak = 1 := by
  decide +kernel

theorem execution_from_history : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧
    LifetimeReadiness.normalize 100 result = LifetimeReadiness.normalize 100
      (LifetimeFraming.remembering actual.peak storage.ledger) ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest) :
    ∃ middle, Lifetimes.run timing program.env front actual = some middle ∧
      middle.peak ≤ max actual.peak storage.budget.qubits :=
  storage.ready_prefix actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

theorem real_input_readiness : ∀ lease ∈ actual.live, lease.busyUntil ≤ 100 := by
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean actual_caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean execution_from_history
#verify_clean every_prefix
#verify_clean real_input_readiness

def firstOp := (CallLifetimeContract.ordered program.env sourceCall.ops).head?.get
  (by decide +kernel)
def earlyOp : SysOp := {firstOp with startAt := ⟨.lit 99, .ns⟩}
def reference := Lifetimes.initial (CallLifetimeContract.borrowed program.env
  (CallLifetimeContract.ordered program.env sourceCall.ops))

theorem before_entry_normalization_is_insufficient :
    LifetimeReadiness.normalize 100 actual = LifetimeReadiness.normalize 100 reference ∧
    (Lifetimes.step timing program.env reference earlyOp).isSome = true ∧
    Lifetimes.step timing program.env actual earlyOp = none := by decide +kernel
#verify_clean before_entry_normalization_is_insufficient

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1))).get
    (by decide +kernel)
def entrySnapshot : CallMemoryReturn.ReadySnapshot beforeEntry before :=
  ⟨[], by decide +kernel, before.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
def afterEntry := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 1 exported)).get (by decide +kernel)

theorem entry_admitted : QParamSpecSys.CallMemory.step timing program.env beforeEntry
    (.enter 1 exported) = some afterEntry := by decide +kernel

theorem entry_implies_physical_readiness : ∀ key ∈ exported.borrowed,
    Lifetimes.available before exported.start key = true :=
  CallEntryReadiness.entry_physical_ready entrySnapshot (by decide +kernel) entry_admitted

def introduced := CallEntryReadiness.initialSnapshot 1 exported (by decide +kernel)
def entryOwnership : CallMemoryReturn.ReadySnapshot afterEntry before :=
  CallEntryReadiness.enter entrySnapshot introduced
    (CallEntryReadiness.initialSnapshot_empty 1 exported (by decide +kernel))
    (by decide +kernel) entry_admitted

#verify_clean entryOwnership
#verify_clean entrySnapshot
#verify_clean entry_admitted
#verify_clean entry_implies_physical_readiness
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

theorem separated_before_entry : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated (VerifiedResources.dataInputs 1) (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1)) = some beforeEntry by
        decide +kernel)

theorem actual_entry_view : ∃ callee : CallMemoryRefinement.LocalSnapshot,
    callee.frame = (1, exported) ∧
    callee.localState.live = entrySnapshot.outside.filter
      (fun lease ↦ exported.borrowed.contains lease.key) ∧
    callee.localState.lastStart = before.lastStart ∧
    CallBorrowedView.Agrees entrySnapshot.outside callee ∧ CallBorrowedView.CoversPrivate callee ∧
    CallMemoryReturn.privateLeases callee = [] ∧
    (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ exported.start) :=
  CallBorrowedView.entry_view entrySnapshot separated_before_entry entry_admitted
#verify_clean separated_before_entry
#verify_clean actual_entry_view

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

end after_gate

namespace different_ready
sys_certify_scheduled_resources from "FormalRV/Examples/CallReadiness/different_ready.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 1300 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 3 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def before := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 2)
  (Lifetimes.initial (VerifiedResources.dataInputs 2))).get (by decide +kernel)
def actual : Lifetimes.Ledger := before

theorem actual_caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 2)
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some before := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 200, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 3 ∧ actual.peak = 2 := by
  decide +kernel

theorem execution_from_history : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧
    LifetimeReadiness.normalize 200 result = LifetimeReadiness.normalize 200
      (LifetimeFraming.remembering actual.peak storage.ledger) ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest) :
    ∃ middle, Lifetimes.run timing program.env front actual = some middle ∧
      middle.peak ≤ max actual.peak storage.budget.qubits :=
  storage.ready_prefix actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

theorem real_input_readiness : ∀ lease ∈ actual.live, lease.busyUntil ≤ 200 := by
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean actual_caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean execution_from_history
#verify_clean every_prefix
#verify_clean real_input_readiness

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2))).get
    (by decide +kernel)
def entrySnapshot : CallMemoryReturn.ReadySnapshot beforeEntry before :=
  ⟨[], by decide +kernel, before.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
def afterEntry := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 2 exported)).get (by decide +kernel)

theorem entry_admitted : QParamSpecSys.CallMemory.step timing program.env beforeEntry
    (.enter 2 exported) = some afterEntry := by decide +kernel

theorem entry_implies_physical_readiness : ∀ key ∈ exported.borrowed,
    Lifetimes.available before exported.start key = true :=
  CallEntryReadiness.entry_physical_ready entrySnapshot (by decide +kernel) entry_admitted

def introduced := CallEntryReadiness.initialSnapshot 2 exported (by decide +kernel)
def entryOwnership : CallMemoryReturn.ReadySnapshot afterEntry before :=
  CallEntryReadiness.enter entrySnapshot introduced
    (CallEntryReadiness.initialSnapshot_empty 2 exported (by decide +kernel))
    (by decide +kernel) entry_admitted

#verify_clean entryOwnership
#verify_clean entrySnapshot
#verify_clean entry_admitted
#verify_clean entry_implies_physical_readiness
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

theorem separated_before_entry : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated (VerifiedResources.dataInputs 2) (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2)) = some beforeEntry by
        decide +kernel)

theorem actual_entry_view : ∃ callee : CallMemoryRefinement.LocalSnapshot,
    callee.frame = (2, exported) ∧
    callee.localState.live = entrySnapshot.outside.filter
      (fun lease ↦ exported.borrowed.contains lease.key) ∧
    callee.localState.lastStart = before.lastStart ∧
    CallBorrowedView.Agrees entrySnapshot.outside callee ∧ CallBorrowedView.CoversPrivate callee ∧
    CallMemoryReturn.privateLeases callee = [] ∧
    (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ exported.start) :=
  CallBorrowedView.entry_view entrySnapshot separated_before_entry entry_admitted
#verify_clean separated_before_entry
#verify_clean actual_entry_view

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

end different_ready

namespace history_peak
sys_certify_scheduled_resources from "FormalRV/Examples/CallReadiness/history_peak.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 2200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 1100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def before := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 3)
  (Lifetimes.initial (VerifiedResources.dataInputs 1))).get (by decide +kernel)
def actual : Lifetimes.Ledger := before

theorem actual_caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 3)
    (Lifetimes.initial (VerifiedResources.dataInputs 1)) = some before := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 1100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ actual.peak = 4 := by
  decide +kernel

theorem execution_from_history : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧
    LifetimeReadiness.normalize 1100 result = LifetimeReadiness.normalize 1100
      (LifetimeFraming.remembering actual.peak storage.ledger) ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest) :
    ∃ middle, Lifetimes.run timing program.env front actual = some middle ∧
      middle.peak ≤ max actual.peak storage.budget.qubits :=
  storage.ready_prefix actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

theorem real_input_readiness : ∀ lease ∈ actual.live, lease.busyUntil ≤ 1100 := by
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean actual_caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean execution_from_history
#verify_clean every_prefix
#verify_clean real_input_readiness

theorem historical_peak_retained : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧ result.peak = 4 := by
  obtain ⟨result, ran, _, peak, _⟩ := execution_from_history
  exact ⟨result, ran, peak.trans (by decide +kernel)⟩
#verify_clean historical_peak_retained

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 3)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1))).get
    (by decide +kernel)
def entrySnapshot : CallMemoryReturn.ReadySnapshot beforeEntry before :=
  ⟨[], by decide +kernel, before.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
def afterEntry := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 3 exported)).get (by decide +kernel)

theorem entry_admitted : QParamSpecSys.CallMemory.step timing program.env beforeEntry
    (.enter 3 exported) = some afterEntry := by decide +kernel

theorem entry_implies_physical_readiness : ∀ key ∈ exported.borrowed,
    Lifetimes.available before exported.start key = true :=
  CallEntryReadiness.entry_physical_ready entrySnapshot (by decide +kernel) entry_admitted

def introduced := CallEntryReadiness.initialSnapshot 3 exported (by decide +kernel)
def entryOwnership : CallMemoryReturn.ReadySnapshot afterEntry before :=
  CallEntryReadiness.enter entrySnapshot introduced
    (CallEntryReadiness.initialSnapshot_empty 3 exported (by decide +kernel))
    (by decide +kernel) entry_admitted

#verify_clean entryOwnership
#verify_clean entrySnapshot
#verify_clean entry_admitted
#verify_clean entry_implies_physical_readiness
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

theorem separated_before_entry : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated (VerifiedResources.dataInputs 1) (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 3)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 1)) = some beforeEntry by
        decide +kernel)

theorem actual_entry_view : ∃ callee : CallMemoryRefinement.LocalSnapshot,
    callee.frame = (3, exported) ∧
    callee.localState.live = entrySnapshot.outside.filter
      (fun lease ↦ exported.borrowed.contains lease.key) ∧
    callee.localState.lastStart = before.lastStart ∧
    CallBorrowedView.Agrees entrySnapshot.outside callee ∧ CallBorrowedView.CoversPrivate callee ∧
    CallMemoryReturn.privateLeases callee = [] ∧
    (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ exported.start) :=
  CallBorrowedView.entry_view entrySnapshot separated_before_entry entry_admitted
#verify_clean separated_before_entry
#verify_clean actual_entry_view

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

end history_peak

namespace two_calls
sys_certify_scheduled_resources from "FormalRV/Examples/CallReadiness/two_calls.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1200 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def before := (Lifetimes.run timing program.env (certificate.execution.region.ops.take 2)
  (Lifetimes.initial (VerifiedResources.dataInputs 2))).get (by decide +kernel)
def actual : Lifetimes.Ledger :=
  ⟨before.live.filter (fun lease ↦ lease.key == (.data, 0)), 1, before.lastStart⟩

theorem actual_caller_prefix : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 2)
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) = some before := by decide +kernel

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "work" [.lit 0, .lit 0] ⟨.lit 100, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ actual.peak = 1 := by
  decide +kernel

theorem execution_from_history : ∃ result,
    Lifetimes.run timing program.env (CallLifetimeContract.ordered program.env sourceCall.ops)
      actual = some result ∧
    LifetimeReadiness.normalize 100 result = LifetimeReadiness.normalize 100
      (LifetimeFraming.remembering actual.peak storage.ledger) ∧
    result.peak = max actual.peak storage.ledger.peak ∧
    result.peak ≤ max actual.peak storage.budget.qubits :=
  storage.run_ready actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem every_prefix {front rest : List SysOp}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest) :
    ∃ middle, Lifetimes.run timing program.env front actual = some middle ∧
      middle.peak ≤ max actual.peak storage.budget.qubits :=
  storage.ready_prefix actual (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) partition

theorem real_input_readiness : ∀ lease ∈ actual.live, lease.busyUntil ≤ 100 := by
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean actual_caller_prefix
#verify_clean local_source
#verify_clean local_observation
#verify_clean execution_from_history
#verify_clean every_prefix
#verify_clean real_input_readiness

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 1, .lit 1] ⟨.lit 100, .ns⟩).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "work"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)
def rightActual : Lifetimes.Ledger :=
  ⟨before.live.filter (fun lease ↦ lease.key == (.data, 1)), 1, before.lastStart⟩

def leftOps := CallLifetimeContract.ordered program.env sourceCall.ops
def rightOps := CallLifetimeContract.ordered program.env rightCall.ops
def interleaved := (certificate.execution.region.ops.drop 2).take 6
def leftFoot : List Lifetimes.Key := [(.data, 0), (.anc, 0)]
def rightFoot : List Lifetimes.Key := [(.data, 1), (.anc, 1)]

theorem source_weave : LifetimeInterleaving.Weave leftOps rightOps interleaved := by
  refine .left _ ?_
  refine .left _ ?_
  refine .right _ ?_
  refine .right _ ?_
  refine .left _ ?_
  refine .right _ ?_
  exact .nil

theorem actual_inputs_not_initial : actual.live ≠ (Lifetimes.initial [(.data, 0)]).live ∧
    rightActual.live ≠ (Lifetimes.initial [(.data, 1)]).live := by decide +kernel

theorem concurrent_execution_from_history : ∃ result,
    Lifetimes.run timing program.env interleaved before = some result ∧ result.peak ≤ 4 := by
  obtain ⟨leftEnd, leftRun, _, leftPeak, _⟩ := execution_from_history
  obtain ⟨rightEnd, rightRun, _, rightPeak, _⟩ := rightStorage.run_ready rightActual
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have budget : leftEnd.peak + rightEnd.peak ≤ 4 := by
    rw [leftPeak, rightPeak]
    decide +kernel
  obtain ⟨result, ran, _, bound⟩ := LifetimeInterleaving.run_weave
    (leftFoot := leftFoot) (rightFoot := rightFoot) (by simp [leftFoot, rightFoot])
    source_weave leftRun rightRun
    (by unfold LifetimeInterleaving.covers; decide +kernel)
    (by unfold LifetimeInterleaving.covers; decide +kernel)
    (by unfold LifetimeInterleaving.within; decide +kernel)
    (by unfold LifetimeInterleaving.within; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (global := before) (by decide +kernel) (by decide +kernel) budget (by decide +kernel)
  exact ⟨result, ran, bound⟩

#verify_clean source_weave
#verify_clean actual_inputs_not_initial
#verify_clean concurrent_execution_from_history

def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2))).get
    (by decide +kernel)
def entrySnapshot : CallMemoryReturn.ReadySnapshot beforeEntry before :=
  ⟨[], by decide +kernel, before.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
def afterEntry := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 2 exported)).get (by decide +kernel)

theorem entry_admitted : QParamSpecSys.CallMemory.step timing program.env beforeEntry
    (.enter 2 exported) = some afterEntry := by decide +kernel

theorem entry_implies_physical_readiness : ∀ key ∈ exported.borrowed,
    Lifetimes.available before exported.start key = true :=
  CallEntryReadiness.entry_physical_ready entrySnapshot (by decide +kernel) entry_admitted

def introduced := CallEntryReadiness.initialSnapshot 2 exported (by decide +kernel)
def entryOwnership : CallMemoryReturn.ReadySnapshot afterEntry before :=
  CallEntryReadiness.enter entrySnapshot introduced
    (CallEntryReadiness.initialSnapshot_empty 2 exported (by decide +kernel))
    (by decide +kernel) entry_admitted

#verify_clean entryOwnership
#verify_clean entrySnapshot
#verify_clean entry_admitted
#verify_clean entry_implies_physical_readiness

def activeSnapshot : CallMemoryReturn.ReadySnapshot afterEntry before := entryOwnership
def secondSummary := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).drop 1).head?.get (by decide +kernel)
def secondEntry := (QParamSpecSys.CallMemory.step timing program.env afterEntry
  (.enter 3 secondSummary)).get (by decide +kernel)

theorem entry_with_other_call_active : afterEntry.frames.length = 1 ∧
    secondEntry.frames.length = 2 := by decide +kernel

theorem second_entry_implies_physical_readiness : ∀ key ∈ secondSummary.borrowed,
    Lifetimes.available before secondSummary.start key = true :=
  CallEntryReadiness.entry_physical_ready activeSnapshot (by decide +kernel)
    (show QParamSpecSys.CallMemory.step timing program.env afterEntry
      (.enter 3 secondSummary) = some secondEntry by decide +kernel)

#verify_clean activeSnapshot
#verify_clean entry_with_other_call_active
#verify_clean second_entry_implies_physical_readiness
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

theorem separated_before_entry : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated (VerifiedResources.dataInputs 2) (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2)) = some beforeEntry by
        decide +kernel)

theorem actual_entry_view : ∃ callee : CallMemoryRefinement.LocalSnapshot,
    callee.frame = (2, exported) ∧
    callee.localState.live = entrySnapshot.outside.filter
      (fun lease ↦ exported.borrowed.contains lease.key) ∧
    callee.localState.lastStart = before.lastStart ∧
    CallBorrowedView.Agrees entrySnapshot.outside callee ∧ CallBorrowedView.CoversPrivate callee ∧
    CallMemoryReturn.privateLeases callee = [] ∧
    (∀ lease ∈ callee.localState.live, lease.busyUntil ≤ exported.start) :=
  CallBorrowedView.entry_view entrySnapshot separated_before_entry entry_admitted
#verify_clean separated_before_entry
#verify_clean actual_entry_view

theorem both_entries_separated : CallMemorySeparation.Separated secondEntry :=
  CallMemorySeparation.step_separated
    (CallMemorySeparation.step_separated separated_before_entry entry_admitted)
    (show QParamSpecSys.CallMemory.step timing program.env afterEntry
      (.enter 3 secondSummary) = some secondEntry by decide +kernel)
#verify_clean both_entries_separated

def leftAt0 := (Lifetimes.run timing program.env (leftOps.take 0) actual).get
  (by decide +kernel)
def leftFrame0 : CallMemoryRefinement.LocalSnapshot :=
  ⟨2, exported, leftAt0, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def leftAt1 := (Lifetimes.run timing program.env (leftOps.take 1) actual).get
  (by decide +kernel)
def leftFrame1 : CallMemoryRefinement.LocalSnapshot :=
  ⟨2, exported, leftAt1, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def leftAt2 := (Lifetimes.run timing program.env (leftOps.take 2) actual).get
  (by decide +kernel)
def leftFrame2 : CallMemoryRefinement.LocalSnapshot :=
  ⟨2, exported, leftAt2, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def leftAt3 := (Lifetimes.run timing program.env (leftOps.take 3) actual).get
  (by decide +kernel)
def leftFrame3 : CallMemoryRefinement.LocalSnapshot :=
  ⟨2, exported, leftAt3, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def rightAt0 := (Lifetimes.run timing program.env (rightOps.take 0) rightActual).get
  (by decide +kernel)
def rightFrame0 : CallMemoryRefinement.LocalSnapshot :=
  ⟨3, secondSummary, rightAt0, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def rightAt1 := (Lifetimes.run timing program.env (rightOps.take 1) rightActual).get
  (by decide +kernel)
def rightFrame1 : CallMemoryRefinement.LocalSnapshot :=
  ⟨3, secondSummary, rightAt1, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def rightAt2 := (Lifetimes.run timing program.env (rightOps.take 2) rightActual).get
  (by decide +kernel)
def rightFrame2 : CallMemoryRefinement.LocalSnapshot :=
  ⟨3, secondSummary, rightAt2, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def rightAt3 := (Lifetimes.run timing program.env (rightOps.take 3) rightActual).get
  (by decide +kernel)
def rightFrame3 : CallMemoryRefinement.LocalSnapshot :=
  ⟨3, secondSummary, rightAt3, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def globalAt0 := (Lifetimes.run timing program.env (interleaved.take 0) before).get
  (by decide +kernel)
def physicalSnapshot0 : CallMemoryReturn.ReadySnapshot secondEntry globalAt0 :=
  ⟨[leftFrame0, rightFrame0], by decide +kernel,
    globalAt0.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_0 :
    Lifetimes.step timing program.env globalAt0
      ((leftOps.drop 0).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt0
        ((leftOps.drop 0).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt0
      ((leftOps.drop 0).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot0.outside leftFrame0 [rightFrame0] ++
        leftAt1.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot0 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame0) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot0
#verify_clean internal_step_0

def globalAt1 := (Lifetimes.run timing program.env (interleaved.take 1) before).get
  (by decide +kernel)
def physicalSnapshot1 : CallMemoryReturn.ReadySnapshot secondEntry globalAt1 :=
  ⟨[leftFrame1, rightFrame0], by decide +kernel,
    globalAt1.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_1 :
    Lifetimes.step timing program.env globalAt1
      ((leftOps.drop 1).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt1
        ((leftOps.drop 1).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt1
      ((leftOps.drop 1).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot1.outside leftFrame1 [rightFrame0] ++
        leftAt2.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot1 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame1) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot1
#verify_clean internal_step_1

def globalAt2 := (Lifetimes.run timing program.env (interleaved.take 2) before).get
  (by decide +kernel)
def physicalSnapshot2 : CallMemoryReturn.ReadySnapshot secondEntry globalAt2 :=
  ⟨[leftFrame2, rightFrame0], by decide +kernel,
    globalAt2.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_2 :
    Lifetimes.step timing program.env globalAt2
      ((rightOps.drop 0).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt2
        ((rightOps.drop 0).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt2
      ((rightOps.drop 0).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot2.outside rightFrame0 [leftFrame2] ++
        rightAt1.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot2 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame0) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot2
#verify_clean internal_step_2

def globalAt3 := (Lifetimes.run timing program.env (interleaved.take 3) before).get
  (by decide +kernel)
def physicalSnapshot3 : CallMemoryReturn.ReadySnapshot secondEntry globalAt3 :=
  ⟨[leftFrame2, rightFrame1], by decide +kernel,
    globalAt3.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_3 :
    Lifetimes.step timing program.env globalAt3
      ((rightOps.drop 1).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt3
        ((rightOps.drop 1).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt3
      ((rightOps.drop 1).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot3.outside rightFrame1 [leftFrame2] ++
        rightAt2.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot3 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame1) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot3
#verify_clean internal_step_3

def globalAt4 := (Lifetimes.run timing program.env (interleaved.take 4) before).get
  (by decide +kernel)
def physicalSnapshot4 : CallMemoryReturn.ReadySnapshot secondEntry globalAt4 :=
  ⟨[leftFrame2, rightFrame2], by decide +kernel,
    globalAt4.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_4 :
    Lifetimes.step timing program.env globalAt4
      ((leftOps.drop 2).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt4
        ((leftOps.drop 2).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt4
      ((leftOps.drop 2).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot4.outside leftFrame2 [rightFrame2] ++
        leftAt3.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot4 both_entries_separated
    (front := []) (rest := [rightFrame2]) (callee := leftFrame2) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot4
#verify_clean internal_step_4

def globalAt5 := (Lifetimes.run timing program.env (interleaved.take 5) before).get
  (by decide +kernel)
def physicalSnapshot5 : CallMemoryReturn.ReadySnapshot secondEntry globalAt5 :=
  ⟨[leftFrame3, rightFrame2], by decide +kernel,
    globalAt5.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem internal_step_5 :
    Lifetimes.step timing program.env globalAt5
      ((rightOps.drop 2).head?.get (by decide +kernel)) =
      some (Lifetimes.advance timing program.env globalAt5
        ((rightOps.drop 2).head?.get (by decide +kernel))) ∧
    (Lifetimes.advance timing program.env globalAt5
      ((rightOps.drop 2).head?.get (by decide +kernel))).live.Perm
      (CallBorrowedView.foreign physicalSnapshot5.outside rightFrame2 [leftFrame3] ++
        rightAt3.live) := by
  apply CallBorrowedView.internal_step physicalSnapshot5 both_entries_separated
    (front := [leftFrame3]) (rest := []) (callee := rightFrame2) rfl
  · unfold CallBorrowedView.Agrees
    decide +kernel
  · unfold CallBorrowedView.CoversPrivate
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#verify_clean physicalSnapshot5
#verify_clean internal_step_5

theorem borrowed_history_cannot_be_faked :
    ¬ CallBorrowedView.Agrees entrySnapshot.outside introduced := by
  unfold CallBorrowedView.Agrees
  decide +kernel

theorem simultaneous_private_ownership :
    CallMemoryReturn.privateLeases leftFrame2 = [⟨(.anc, 0), 1100⟩] ∧
    CallMemoryReturn.privateLeases rightFrame2 = [⟨(.anc, 1), 1100⟩] ∧
    globalAt4.live.length = 4 := by decide +kernel
#verify_clean borrowed_history_cannot_be_faked
#verify_clean simultaneous_private_ownership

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

theorem both_entries_locked : CallBorrowedLocks.Locked secondEntry :=
  CallBorrowedLocks.run_locked (CallBorrowedLocks.initial_locked (VerifiedResources.dataInputs 2))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 4)
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2)) = some secondEntry by
        decide +kernel)

def evolving0 := before
def evolvingSnapshot0 : CallMemoryReturn.ReadySnapshot secondEntry evolving0 := physicalSnapshot0

theorem evolving_agreements_0 : ∀ localState ∈ evolvingSnapshot0.locals,
    CallBorrowedView.Agrees evolvingSnapshot0.outside localState := by
  unfold CallBorrowedView.Agrees
  decide +kernel

theorem evolving_coverage_0 : ∀ localState ∈ evolvingSnapshot0.locals,
    CallBorrowedView.CoversPrivate localState := by
  unfold CallBorrowedView.CoversPrivate
  decide +kernel

theorem evolving_bound_0 : evolving0.peak ≤ 4 := by decide +kernel
#verify_clean both_entries_locked
#verify_clean evolving_agreements_0
#verify_clean evolving_coverage_0
#verify_clean evolving_bound_0

def internalOp0 := (leftOps.drop 0).head?.get (by decide +kernel)
def evolving1 := Lifetimes.advance timing program.env evolving0 internalOp0

def evolvingSnapshot1 : CallMemoryReturn.ReadySnapshot secondEntry evolving1 :=
  CallInternalSnapshot.update evolvingSnapshot0 both_entries_separated both_entries_locked
    (front := []) (rest := [rightFrame0]) (callee := leftFrame0)
    (next := leftFrame1) rfl (by decide +kernel)
    (evolving_agreements_0 leftFrame0 (by exact List.mem_cons_self)) evolving_coverage_0
    (show Lifetimes.step timing program.env leftFrame0.localState internalOp0 =
      some leftFrame1.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_1 : ∀ localState ∈ evolvingSnapshot1.locals,
    CallBorrowedView.Agrees evolvingSnapshot1.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot0 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame0)
    (next := leftFrame1) rfl (by decide +kernel) evolving_agreements_0
    (show Lifetimes.step timing program.env leftFrame0.localState internalOp0 =
      some leftFrame1.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_1 : ∀ localState ∈ evolvingSnapshot1.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_0
    (show CallBorrowedView.CoversPrivate leftFrame1 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_0 : Lifetimes.step timing program.env evolving0 internalOp0 =
    some evolving1 :=
  (CallBorrowedView.internal_step evolvingSnapshot0 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame0) rfl
    (evolving_agreements_0 leftFrame0 (by exact List.mem_cons_self)) evolving_coverage_0
    (show Lifetimes.step timing program.env leftFrame0.localState internalOp0 =
      some leftFrame1.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_1 : evolving1.peak ≤ 4 := by
  change max evolving0.peak evolving1.live.length ≤ 4
  exact max_le evolving_bound_0
    (evolvingSnapshot1.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot1
#verify_clean evolving_agreements_1
#verify_clean evolving_coverage_1
#verify_clean evolving_step_0
#verify_clean evolving_bound_1

def internalOp1 := (leftOps.drop 1).head?.get (by decide +kernel)
def evolving2 := Lifetimes.advance timing program.env evolving1 internalOp1

def evolvingSnapshot2 : CallMemoryReturn.ReadySnapshot secondEntry evolving2 :=
  CallInternalSnapshot.update evolvingSnapshot1 both_entries_separated both_entries_locked
    (front := []) (rest := [rightFrame0]) (callee := leftFrame1)
    (next := leftFrame2) rfl (by decide +kernel)
    (evolving_agreements_1 leftFrame1 (by exact List.mem_cons_self)) evolving_coverage_1
    (show Lifetimes.step timing program.env leftFrame1.localState internalOp1 =
      some leftFrame2.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_2 : ∀ localState ∈ evolvingSnapshot2.locals,
    CallBorrowedView.Agrees evolvingSnapshot2.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot1 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame1)
    (next := leftFrame2) rfl (by decide +kernel) evolving_agreements_1
    (show Lifetimes.step timing program.env leftFrame1.localState internalOp1 =
      some leftFrame2.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_2 : ∀ localState ∈ evolvingSnapshot2.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_1
    (show CallBorrowedView.CoversPrivate leftFrame2 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_1 : Lifetimes.step timing program.env evolving1 internalOp1 =
    some evolving2 :=
  (CallBorrowedView.internal_step evolvingSnapshot1 both_entries_separated
    (front := []) (rest := [rightFrame0]) (callee := leftFrame1) rfl
    (evolving_agreements_1 leftFrame1 (by exact List.mem_cons_self)) evolving_coverage_1
    (show Lifetimes.step timing program.env leftFrame1.localState internalOp1 =
      some leftFrame2.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_2 : evolving2.peak ≤ 4 := by
  change max evolving1.peak evolving2.live.length ≤ 4
  exact max_le evolving_bound_1
    (evolvingSnapshot2.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot2
#verify_clean evolving_agreements_2
#verify_clean evolving_coverage_2
#verify_clean evolving_step_1
#verify_clean evolving_bound_2

def internalOp2 := (rightOps.drop 0).head?.get (by decide +kernel)
def evolving3 := Lifetimes.advance timing program.env evolving2 internalOp2

def evolvingSnapshot3 : CallMemoryReturn.ReadySnapshot secondEntry evolving3 :=
  CallInternalSnapshot.update evolvingSnapshot2 both_entries_separated both_entries_locked
    (front := [leftFrame2]) (rest := []) (callee := rightFrame0)
    (next := rightFrame1) rfl (by decide +kernel)
    (evolving_agreements_2 rightFrame0 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_2
    (show Lifetimes.step timing program.env rightFrame0.localState internalOp2 =
      some rightFrame1.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_3 : ∀ localState ∈ evolvingSnapshot3.locals,
    CallBorrowedView.Agrees evolvingSnapshot3.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot2 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame0)
    (next := rightFrame1) rfl (by decide +kernel) evolving_agreements_2
    (show Lifetimes.step timing program.env rightFrame0.localState internalOp2 =
      some rightFrame1.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_3 : ∀ localState ∈ evolvingSnapshot3.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_2
    (show CallBorrowedView.CoversPrivate rightFrame1 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_2 : Lifetimes.step timing program.env evolving2 internalOp2 =
    some evolving3 :=
  (CallBorrowedView.internal_step evolvingSnapshot2 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame0) rfl
    (evolving_agreements_2 rightFrame0 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_2
    (show Lifetimes.step timing program.env rightFrame0.localState internalOp2 =
      some rightFrame1.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_3 : evolving3.peak ≤ 4 := by
  change max evolving2.peak evolving3.live.length ≤ 4
  exact max_le evolving_bound_2
    (evolvingSnapshot3.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot3
#verify_clean evolving_agreements_3
#verify_clean evolving_coverage_3
#verify_clean evolving_step_2
#verify_clean evolving_bound_3

def internalOp3 := (rightOps.drop 1).head?.get (by decide +kernel)
def evolving4 := Lifetimes.advance timing program.env evolving3 internalOp3

def evolvingSnapshot4 : CallMemoryReturn.ReadySnapshot secondEntry evolving4 :=
  CallInternalSnapshot.update evolvingSnapshot3 both_entries_separated both_entries_locked
    (front := [leftFrame2]) (rest := []) (callee := rightFrame1)
    (next := rightFrame2) rfl (by decide +kernel)
    (evolving_agreements_3 rightFrame1 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_3
    (show Lifetimes.step timing program.env rightFrame1.localState internalOp3 =
      some rightFrame2.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_4 : ∀ localState ∈ evolvingSnapshot4.locals,
    CallBorrowedView.Agrees evolvingSnapshot4.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot3 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame1)
    (next := rightFrame2) rfl (by decide +kernel) evolving_agreements_3
    (show Lifetimes.step timing program.env rightFrame1.localState internalOp3 =
      some rightFrame2.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_4 : ∀ localState ∈ evolvingSnapshot4.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_3
    (show CallBorrowedView.CoversPrivate rightFrame2 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_3 : Lifetimes.step timing program.env evolving3 internalOp3 =
    some evolving4 :=
  (CallBorrowedView.internal_step evolvingSnapshot3 both_entries_separated
    (front := [leftFrame2]) (rest := []) (callee := rightFrame1) rfl
    (evolving_agreements_3 rightFrame1 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_3
    (show Lifetimes.step timing program.env rightFrame1.localState internalOp3 =
      some rightFrame2.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_4 : evolving4.peak ≤ 4 := by
  change max evolving3.peak evolving4.live.length ≤ 4
  exact max_le evolving_bound_3
    (evolvingSnapshot4.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot4
#verify_clean evolving_agreements_4
#verify_clean evolving_coverage_4
#verify_clean evolving_step_3
#verify_clean evolving_bound_4

def internalOp4 := (leftOps.drop 2).head?.get (by decide +kernel)
def evolving5 := Lifetimes.advance timing program.env evolving4 internalOp4

def evolvingSnapshot5 : CallMemoryReturn.ReadySnapshot secondEntry evolving5 :=
  CallInternalSnapshot.update evolvingSnapshot4 both_entries_separated both_entries_locked
    (front := []) (rest := [rightFrame2]) (callee := leftFrame2)
    (next := leftFrame3) rfl (by decide +kernel)
    (evolving_agreements_4 leftFrame2 (by exact List.mem_cons_self)) evolving_coverage_4
    (show Lifetimes.step timing program.env leftFrame2.localState internalOp4 =
      some leftFrame3.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_5 : ∀ localState ∈ evolvingSnapshot5.locals,
    CallBorrowedView.Agrees evolvingSnapshot5.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot4 both_entries_separated
    (front := []) (rest := [rightFrame2]) (callee := leftFrame2)
    (next := leftFrame3) rfl (by decide +kernel) evolving_agreements_4
    (show Lifetimes.step timing program.env leftFrame2.localState internalOp4 =
      some leftFrame3.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_5 : ∀ localState ∈ evolvingSnapshot5.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_4
    (show CallBorrowedView.CoversPrivate leftFrame3 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_4 : Lifetimes.step timing program.env evolving4 internalOp4 =
    some evolving5 :=
  (CallBorrowedView.internal_step evolvingSnapshot4 both_entries_separated
    (front := []) (rest := [rightFrame2]) (callee := leftFrame2) rfl
    (evolving_agreements_4 leftFrame2 (by exact List.mem_cons_self)) evolving_coverage_4
    (show Lifetimes.step timing program.env leftFrame2.localState internalOp4 =
      some leftFrame3.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_5 : evolving5.peak ≤ 4 := by
  change max evolving4.peak evolving5.live.length ≤ 4
  exact max_le evolving_bound_4
    (evolvingSnapshot5.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot5
#verify_clean evolving_agreements_5
#verify_clean evolving_coverage_5
#verify_clean evolving_step_4
#verify_clean evolving_bound_5

def internalOp5 := (rightOps.drop 2).head?.get (by decide +kernel)
def evolving6 := Lifetimes.advance timing program.env evolving5 internalOp5

def evolvingSnapshot6 : CallMemoryReturn.ReadySnapshot secondEntry evolving6 :=
  CallInternalSnapshot.update evolvingSnapshot5 both_entries_separated both_entries_locked
    (front := [leftFrame3]) (rest := []) (callee := rightFrame2)
    (next := rightFrame3) rfl (by decide +kernel)
    (evolving_agreements_5 rightFrame2 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_5
    (show Lifetimes.step timing program.env rightFrame2.localState internalOp5 =
      some rightFrame3.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem evolving_agreements_6 : ∀ localState ∈ evolvingSnapshot6.locals,
    CallBorrowedView.Agrees evolvingSnapshot6.outside localState :=
  CallInternalSnapshot.all_agree_after evolvingSnapshot5 both_entries_separated
    (front := [leftFrame3]) (rest := []) (callee := rightFrame2)
    (next := rightFrame3) rfl (by decide +kernel) evolving_agreements_5
    (show Lifetimes.step timing program.env rightFrame2.localState internalOp5 =
      some rightFrame3.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)

theorem evolving_coverage_6 : ∀ localState ∈ evolvingSnapshot6.locals,
    CallBorrowedView.CoversPrivate localState :=
  CallInternalSnapshot.covered_after evolving_coverage_5
    (show CallBorrowedView.CoversPrivate rightFrame3 by
      unfold CallBorrowedView.CoversPrivate; decide +kernel)

theorem evolving_step_5 : Lifetimes.step timing program.env evolving5 internalOp5 =
    some evolving6 :=
  (CallBorrowedView.internal_step evolvingSnapshot5 both_entries_separated
    (front := [leftFrame3]) (rest := []) (callee := rightFrame2) rfl
    (evolving_agreements_5 rightFrame2 (by exact List.mem_cons_of_mem _ List.mem_cons_self))
    evolving_coverage_5
    (show Lifetimes.step timing program.env rightFrame2.localState internalOp5 =
      some rightFrame3.localState by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1

theorem evolving_bound_6 : evolving6.peak ≤ 4 := by
  change max evolving5.peak evolving6.live.length ≤ 4
  exact max_le evolving_bound_5
    (evolvingSnapshot6.toSnapshot.live_bound.trans (by decide +kernel))
#verify_clean evolvingSnapshot6
#verify_clean evolving_agreements_6
#verify_clean evolving_coverage_6
#verify_clean evolving_step_5
#verify_clean evolving_bound_6

theorem evolving_source_trace : Lifetimes.run timing program.env interleaved before =
    some evolving6 := by
  have source : interleaved =
      [internalOp0, internalOp1, internalOp2, internalOp3, internalOp4, internalOp5] := by
    decide +kernel
  rw [source]
  change Lifetimes.run timing program.env
    [internalOp0, internalOp1, internalOp2, internalOp3, internalOp4, internalOp5] evolving0 = _
  simp only [Lifetimes.run, evolving_step_0, evolving_step_1, evolving_step_2,
    evolving_step_3, evolving_step_4, evolving_step_5, Option.bind_some]

def firstReturned := (QParamSpecSys.CallMemory.step timing program.env secondEntry
  (.leave 2 exported)).get (by decide +kernel)
def secondReturned := (QParamSpecSys.CallMemory.step timing program.env firstReturned
  (.leave 3 secondSummary)).get (by decide +kernel)

def firstReturnedSnapshot : CallMemoryReturn.ReadySnapshot firstReturned evolving6 :=
  evolvingSnapshot6.leave (timing := timing) (env := program.env)
    (front := []) (rest := [rightFrame3]) (callee := leftFrame3) rfl
    both_entries_separated.ids (by constructor <;> decide +kernel)
    (by decide +kernel)

def secondReturnedSnapshot : CallMemoryReturn.ReadySnapshot secondReturned evolving6 :=
  firstReturnedSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) (callee := rightFrame3) rfl
    (CallMemoryReturn.step_ids_unique both_entries_separated.ids
      (show QParamSpecSys.CallMemory.step timing program.env secondEntry
        (.leave 2 exported) = some firstReturned by decide +kernel))
    (by constructor <;> decide +kernel) (by decide +kernel)

theorem completed_ownership_trace : secondReturnedSnapshot.locals = [] ∧
    secondReturned.frames = [] ∧ evolving6.peak = 4 ∧ evolving6.live.length = 2 := by
  decide +kernel

theorem caller_ready_after_constructed_returns :
    Lifetimes.available evolving6 1100 (.data, 0) = true ∧
    Lifetimes.available evolving6 1100 (.data, 1) = true := by
  constructor
  · exact secondReturnedSnapshot.outside_available (by decide +kernel) (by decide +kernel)
  · exact secondReturnedSnapshot.outside_available (by decide +kernel) (by decide +kernel)
#verify_clean evolving_source_trace
#verify_clean firstReturnedSnapshot
#verify_clean secondReturnedSnapshot
#verify_clean completed_ownership_trace
#verify_clean caller_ready_after_constructed_returns

theorem evolving_combined_rule :
    ∃ result : CallMemoryReturn.ReadySnapshot secondEntry evolving1,
      Lifetimes.step timing program.env evolving0 internalOp0 = some evolving1 ∧
      result.locals = [leftFrame1, rightFrame0] ∧
      result.outside = evolvingSnapshot0.outside.map
        (CallInternalSnapshot.refresh timing program.env internalOp0) ∧
      (∀ localState ∈ result.locals, CallBorrowedView.Agrees result.outside localState ∧
        CallBorrowedView.CoversPrivate localState) ∧
      evolving1.peak ≤ max evolving0.peak (QParamSpecSys.CallMemory.demand secondEntry) :=
  CallInternalSnapshot.step_preserves evolvingSnapshot0 both_entries_separated both_entries_locked
    (front := []) (rest := [rightFrame0]) (callee := leftFrame0) (next := leftFrame1)
    rfl (by decide +kernel) evolving_agreements_0 evolving_coverage_0
    (by unfold CallBorrowedView.CoversPrivate; decide +kernel)
    (show Lifetimes.step timing program.env leftFrame0.localState internalOp0 =
      some leftFrame1.localState by decide +kernel)
    (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
    (by decide +kernel) (by decide +kernel)
#verify_clean evolving_combined_rule

end two_calls
end FormalRV.Examples.CallReadiness
