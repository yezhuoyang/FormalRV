import FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot
import FormalRV.QParamSpecSys.CallExecution.CallBorrowedView
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.CallLeases.CallMemoryReturn
import FormalRV.QParamSpecSys.Services.CallServiceContract

namespace FormalRV.Examples.CallReturn
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace first_return
sys_certify_scheduled_resources from "FormalRV/Examples/CallReturn/first_return.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 3100 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def leftCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftStorage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  leftCall.services.group.reservation.startNs leftCall.services.group.reservation.finishNs
  leftCall.ops).get (by decide +kernel)
def leftSummary := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).drop 0).head?.get (by decide +kernel)
def left := CallMemoryReturn.of_contract_finish 0 leftSummary leftStorage
  (by decide +kernel) (by decide +kernel)
theorem left_finished : CallMemoryReturn.Finished left :=
  CallMemoryReturn.of_contract_finish_finished 0 leftSummary leftStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 1, .lit 1] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)
def rightSummary := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).drop 1).head?.get (by decide +kernel)
def right := CallMemoryReturn.of_contract_finish 1 rightSummary rightStorage
  (by decide +kernel) (by decide +kernel)
theorem right_finished : CallMemoryReturn.Finished right :=
  CallMemoryReturn.of_contract_finish_finished 1 rightSummary rightStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2)
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
  rootInitial).get (by decide +kernel)
def beforePhysical := (Lifetimes.run timing program.env
  (certificate.execution.region.ops.take 6) rootInitial.outside).get (by decide +kernel)
theorem actual_prefix_run : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 6) rootInitial.outside = some beforePhysical := by
  decide +kernel

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[left, right], by decide +kernel, beforePhysical.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
      rootInitial = some beforeReturn by decide +kernel)

def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 leftSummary)).get (by decide +kernel)
def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := [right]) rfl unique_frame_ids left_finished
    (by decide +kernel)
theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env) beforeSnapshot
    (front := []) (rest := [right]) rfl unique_frame_ids left_finished
    (by decide +kernel) (by decide +kernel)
theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 4 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 3 := by decide +kernel
theorem other_frame_retained : afterReturn.frames = [right.frame] := by decide +kernel

def callerOps := source_services.block.actions.filterMap fun action ↦ match action with
  | .primitive op => some op
  | .call _ => none
def firstCaller := callerOps.head?.get (by decide +kernel)
def earlyOther := {(callerOps.drop 1).head?.get (by decide +kernel) with
  startAt := ⟨.lit 2000, .ns⟩}
theorem caller_use_allowed :
    (QParamSpecSys.CallMemory.step timing program.env afterReturn
      (.primitive firstCaller)).isSome = true ∧
    (Lifetimes.step timing program.env beforePhysical firstCaller).isSome = true := by
  decide +kernel
theorem other_call_use_refused : QParamSpecSys.CallMemory.step timing program.env afterReturn
    (.primitive earlyOther) = none := by decide +kernel
theorem physical_readiness_is_insufficient :
    (Lifetimes.step timing program.env beforePhysical earlyOther).isSome = true := by
  decide +kernel
theorem returned_borrowed_ready :
    Lifetimes.available beforePhysical 2000 (⟨.data, 0⟩) = true :=
  afterSnapshot.outside_available (by decide +kernel) (by decide +kernel)

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 leftSummary) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 3 _).symm _ afterSnapshot.toSnapshot
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean left_finished
#verify_clean right_finished
#verify_clean actual_prefix_run
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean other_frame_retained
#verify_clean caller_use_allowed
#verify_clean other_call_use_refused
#verify_clean physical_readiness_is_insufficient
#verify_clean returned_borrowed_ready
#verify_clean second_return_refused
#verify_clean returned_source_capacity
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

end first_return

namespace last_return
sys_certify_scheduled_resources from "FormalRV/Examples/CallReturn/last_return.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 3100 := by
  decide +kernel
theorem memory_observation : source_services.memory.final.peak = 4 := by decide +kernel

def leftCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 0, .lit 0, .lit 3000] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftStorage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  leftCall.services.group.reservation.startNs leftCall.services.group.reservation.finishNs
  leftCall.ops).get (by decide +kernel)
def leftSummary := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).drop 0).head?.get (by decide +kernel)
def left := CallMemoryReturn.of_contract_finish 0 leftSummary leftStorage
  (by decide +kernel) (by decide +kernel)
theorem left_finished : CallMemoryReturn.Finished left :=
  CallMemoryReturn.of_contract_finish_finished 0 leftSummary leftStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 1, .lit 1, .lit 1000] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)
def rightSummary := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).drop 1).head?.get (by decide +kernel)
def right := CallMemoryReturn.of_contract_finish 1 rightSummary rightStorage
  (by decide +kernel) (by decide +kernel)
theorem right_finished : CallMemoryReturn.Finished right :=
  CallMemoryReturn.of_contract_finish_finished 1 rightSummary rightStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2)
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
  rootInitial).get (by decide +kernel)
def beforePhysical := (Lifetimes.run timing program.env
  (certificate.execution.region.ops.take 6) rootInitial.outside).get (by decide +kernel)
theorem actual_prefix_run : Lifetimes.run timing program.env
    (certificate.execution.region.ops.take 6) rootInitial.outside = some beforePhysical := by
  decide +kernel

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[left, right], by decide +kernel, beforePhysical.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
      rootInitial = some beforeReturn by decide +kernel)

def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 1 rightSummary)).get (by decide +kernel)
def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := [left]) (rest := []) rfl unique_frame_ids right_finished
    (by decide +kernel)
theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env) beforeSnapshot
    (front := [left]) (rest := []) rfl unique_frame_ids right_finished
    (by decide +kernel) (by decide +kernel)
theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 4 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 3 := by decide +kernel
theorem other_frame_retained : afterReturn.frames = [left.frame] := by decide +kernel

def callerOps := source_services.block.actions.filterMap fun action ↦ match action with
  | .primitive op => some op
  | .call _ => none
def firstCaller := callerOps.head?.get (by decide +kernel)
def earlyOther := {(callerOps.drop 1).head?.get (by decide +kernel) with
  startAt := ⟨.lit 2000, .ns⟩}
theorem caller_use_allowed :
    (QParamSpecSys.CallMemory.step timing program.env afterReturn
      (.primitive firstCaller)).isSome = true ∧
    (Lifetimes.step timing program.env beforePhysical firstCaller).isSome = true := by
  decide +kernel
theorem other_call_use_refused : QParamSpecSys.CallMemory.step timing program.env afterReturn
    (.primitive earlyOther) = none := by decide +kernel
theorem physical_readiness_is_insufficient :
    (Lifetimes.step timing program.env beforePhysical earlyOther).isSome = true := by
  decide +kernel
theorem returned_borrowed_ready :
    Lifetimes.available beforePhysical 2000 (⟨.data, 1⟩) = true :=
  afterSnapshot.outside_available (by decide +kernel) (by decide +kernel)

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 1 rightSummary) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 3 _).symm _ afterSnapshot.toSnapshot
  decide +kernel
#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean left_finished
#verify_clean right_finished
#verify_clean actual_prefix_run
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean other_frame_retained
#verify_clean caller_use_allowed
#verify_clean other_call_use_refused
#verify_clean physical_readiness_is_insufficient
#verify_clean returned_borrowed_ready
#verify_clean second_return_refused
#verify_clean returned_source_capacity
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

end last_return
end FormalRV.Examples.CallReturn
