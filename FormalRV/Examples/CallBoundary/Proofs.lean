import FormalRV.QParamSpecSys.CallExecution.CallBoundaryCoherence
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract

namespace FormalRV.Examples.CallBoundary
open QParamSpecSys FormalRV.System.SysProg
open CallMemoryReturn CallMemoryRefinement CallBoundaryCoherence
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace ancilla_outputs
sys_certify_scheduled_resources from "FormalRV/Examples/CallBoundary/ancilla_outputs.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel

def inputs := VerifiedResources.dataInputs 2
def initialPhysical := Lifetimes.initial inputs
def initialReserved := QParamSpecSys.CallMemory.initial inputs
def initialSnapshot : ReadySnapshot initialReserved initialPhysical :=
  ⟨[], rfl, initialPhysical.live, by decide +kernel, by decide +kernel, by decide +kernel⟩

def summaries := source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none

def leftSummary := summaries.head?.get (by decide +kernel)
def rightSummary := (summaries.drop 1).head?.get (by decide +kernel)
def firstEntry := (QParamSpecSys.CallMemory.step timing program.env initialReserved
  (.enter 0 leftSummary)).get (by decide +kernel)
def bothEntries := (QParamSpecSys.CallMemory.step timing program.env firstEntry
  (.enter 1 rightSummary)).get (by decide +kernel)

theorem constructed_entries : ∃ result : ReadySnapshot bothEntries initialPhysical,
    result.locals.length = 2 ∧ result.outside = initialPhysical.live ∧ Coherent result ∧
    CallMemorySeparation.Separated bothEntries ∧ CallBorrowedLocks.Locked bothEntries := by
  obtain ⟨left, first, _, firstLocals, firstOutside, firstCoherent, _, _, _, _, sep, locked⟩ :=
    enter_preserves initialSnapshot (by intro callee member; simp [initialSnapshot] at member)
      (CallMemorySeparation.initial_separated inputs (by decide +kernel))
      (CallBorrowedLocks.initial_locked inputs)
      (show QParamSpecSys.CallMemory.step timing program.env initialReserved
        (.enter 0 leftSummary) = some firstEntry by decide +kernel)
  obtain ⟨right, second, _, secondLocals, secondOutside, secondCoherent, _, _, _, _, sep, locked⟩ :=
    enter_preserves first firstCoherent sep locked
      (show QParamSpecSys.CallMemory.step timing program.env firstEntry
        (.enter 1 rightSummary) = some bothEntries by decide +kernel)
  refine ⟨second, ?_, secondOutside.trans firstOutside, secondCoherent, sep, locked⟩
  simp [secondLocals, firstLocals, initialSnapshot]

def leftCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftStorage := (CallLifetimeContract.certify timing program.env specFields "work"
  leftCall.services.group.reservation.startNs leftCall.services.group.reservation.finishNs
  leftCall.ops).get (by decide +kernel)
def left := of_contract_finish 0 leftSummary leftStorage
  (by decide +kernel) (by decide +kernel)
theorem left_finished : Finished left :=
  of_contract_finish_finished 0 leftSummary leftStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 1, .lit 1] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "work"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)
def right := of_contract_finish 1 rightSummary rightStorage
  (by decide +kernel) (by decide +kernel)
theorem right_finished : Finished right :=
  of_contract_finish_finished 1 rightSummary rightStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def internalOps := CallLifetimeContract.ordered program.env (leftCall.ops ++ rightCall.ops)
def beforePhysical := (Lifetimes.run timing program.env internalOps initialPhysical).get
  (by decide +kernel)

theorem actual_source_prefix :
    internalOps = (CallLifetimeContract.ordered program.env certificate.execution.region.ops).take
      internalOps.length ∧
    Lifetimes.run timing program.env internalOps initialPhysical = some beforePhysical := by
  decide +kernel

def beforeSnapshot : ReadySnapshot bothEntries beforePhysical :=
  ⟨[left, right], by decide +kernel,
    beforePhysical.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_coherent : Coherent beforeSnapshot := by
  intro callee member
  change callee ∈ [left, right] at member
  rcases List.mem_cons.mp member with equal | member
  · subst callee
    constructor
    · unfold CallBorrowedView.Agrees; decide +kernel
    · unfold CallBorrowedView.CoversPrivate; decide +kernel
  · have equal : callee = right := by simpa using member
    subst callee
    constructor
    · unfold CallBorrowedView.Agrees; decide +kernel
    · unfold CallBorrowedView.CoversPrivate; decide +kernel

theorem both_separated : CallMemorySeparation.Separated bothEntries := by
  obtain ⟨_, _, _, _, separated, _⟩ := constructed_entries
  exact separated

def after_left := (QParamSpecSys.CallMemory.step timing program.env bothEntries
  (.leave 0 leftSummary)).get (by decide +kernel)
def returned_left : ReadySnapshot after_left beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := [right]) (callee := left) rfl both_separated.ids
    left_finished (by decide +kernel)

theorem coherent_after_left : Coherent returned_left :=
  leave_coherent beforeSnapshot before_coherent both_separated
    (front := []) (rest := [right]) (callee := left) rfl left_finished
    (show QParamSpecSys.CallMemory.step timing program.env bothEntries
      (.leave 0 leftSummary) = some after_left by decide +kernel)

theorem transfer_left_observation : leftSummary.outputs.length = 1 ∧
    returned_left.outside.length = 3 ∧ returned_left.locals.length = 1 ∧
    beforePhysical.live.length = 4 ∧ beforePhysical.peak = 4 := by decide +kernel

def after_right := (QParamSpecSys.CallMemory.step timing program.env bothEntries
  (.leave 1 rightSummary)).get (by decide +kernel)
def returned_right : ReadySnapshot after_right beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := [left]) (rest := []) (callee := right) rfl both_separated.ids
    right_finished (by decide +kernel)

theorem coherent_after_right : Coherent returned_right :=
  leave_coherent beforeSnapshot before_coherent both_separated
    (front := [left]) (rest := []) (callee := right) rfl right_finished
    (show QParamSpecSys.CallMemory.step timing program.env bothEntries
      (.leave 1 rightSummary) = some after_right by decide +kernel)

theorem transfer_right_observation : rightSummary.outputs.length = 1 ∧
    returned_right.outside.length = 3 ∧ returned_right.locals.length = 1 ∧
    beforePhysical.live.length = 4 ∧ beforePhysical.peak = 4 := by decide +kernel

#verify_clean hand_observation
#verify_clean initialSnapshot
#verify_clean constructed_entries
#verify_clean left_finished
#verify_clean right_finished
#verify_clean actual_source_prefix
#verify_clean beforeSnapshot
#verify_clean before_coherent
#verify_clean both_separated
#verify_clean returned_left
#verify_clean coherent_after_left
#verify_clean transfer_left_observation
#verify_clean returned_right
#verify_clean coherent_after_right
#verify_clean transfer_right_observation

end ancilla_outputs

namespace magic_outputs
sys_certify_scheduled_resources from "FormalRV/Examples/CallBoundary/magic_outputs.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 8 6100 := by
  decide +kernel

def inputs := VerifiedResources.dataInputs 2
def initialPhysical := Lifetimes.initial inputs
def initialReserved := QParamSpecSys.CallMemory.initial inputs
def initialSnapshot : ReadySnapshot initialReserved initialPhysical :=
  ⟨[], rfl, initialPhysical.live, by decide +kernel, by decide +kernel, by decide +kernel⟩

def summaries := source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none

def leftSummary := summaries.head?.get (by decide +kernel)
def rightSummary := (summaries.drop 1).head?.get (by decide +kernel)
def firstEntry := (QParamSpecSys.CallMemory.step timing program.env initialReserved
  (.enter 0 leftSummary)).get (by decide +kernel)
def bothEntries := (QParamSpecSys.CallMemory.step timing program.env firstEntry
  (.enter 1 rightSummary)).get (by decide +kernel)

theorem constructed_entries : ∃ result : ReadySnapshot bothEntries initialPhysical,
    result.locals.length = 2 ∧ result.outside = initialPhysical.live ∧ Coherent result ∧
    CallMemorySeparation.Separated bothEntries ∧ CallBorrowedLocks.Locked bothEntries := by
  obtain ⟨left, first, _, firstLocals, firstOutside, firstCoherent, _, _, _, _, sep, locked⟩ :=
    enter_preserves initialSnapshot (by intro callee member; simp [initialSnapshot] at member)
      (CallMemorySeparation.initial_separated inputs (by decide +kernel))
      (CallBorrowedLocks.initial_locked inputs)
      (show QParamSpecSys.CallMemory.step timing program.env initialReserved
        (.enter 0 leftSummary) = some firstEntry by decide +kernel)
  obtain ⟨right, second, _, secondLocals, secondOutside, secondCoherent, _, _, _, _, sep, locked⟩ :=
    enter_preserves first firstCoherent sep locked
      (show QParamSpecSys.CallMemory.step timing program.env firstEntry
        (.enter 1 rightSummary) = some bothEntries by decide +kernel)
  refine ⟨second, ?_, secondOutside.trans firstOutside, secondCoherent, sep, locked⟩
  simp [secondLocals, firstLocals, initialSnapshot]

def leftCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftStorage := (CallLifetimeContract.certify timing program.env specFields "work"
  leftCall.services.group.reservation.startNs leftCall.services.group.reservation.finishNs
  leftCall.ops).get (by decide +kernel)
def left := of_contract_finish 0 leftSummary leftStorage
  (by decide +kernel) (by decide +kernel)
theorem left_finished : Finished left :=
  of_contract_finish_finished 0 leftSummary leftStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 1, .lit 3] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def rightStorage := (CallLifetimeContract.certify timing program.env specFields "work"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)
def right := of_contract_finish 1 rightSummary rightStorage
  (by decide +kernel) (by decide +kernel)
theorem right_finished : Finished right :=
  of_contract_finish_finished 1 rightSummary rightStorage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def internalOps := CallLifetimeContract.ordered program.env (leftCall.ops ++ rightCall.ops)
def beforePhysical := (Lifetimes.run timing program.env internalOps initialPhysical).get
  (by decide +kernel)

theorem actual_source_prefix :
    internalOps = (CallLifetimeContract.ordered program.env certificate.execution.region.ops).take
      internalOps.length ∧
    Lifetimes.run timing program.env internalOps initialPhysical = some beforePhysical := by
  decide +kernel

def beforeSnapshot : ReadySnapshot bothEntries beforePhysical :=
  ⟨[left, right], by decide +kernel,
    beforePhysical.live.filter (fun lease ↦ lease.key.1 == .data),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_coherent : Coherent beforeSnapshot := by
  intro callee member
  change callee ∈ [left, right] at member
  rcases List.mem_cons.mp member with equal | member
  · subst callee
    constructor
    · unfold CallBorrowedView.Agrees; decide +kernel
    · unfold CallBorrowedView.CoversPrivate; decide +kernel
  · have equal : callee = right := by simpa using member
    subst callee
    constructor
    · unfold CallBorrowedView.Agrees; decide +kernel
    · unfold CallBorrowedView.CoversPrivate; decide +kernel

theorem both_separated : CallMemorySeparation.Separated bothEntries := by
  obtain ⟨_, _, _, _, separated, _⟩ := constructed_entries
  exact separated

def after_left := (QParamSpecSys.CallMemory.step timing program.env bothEntries
  (.leave 0 leftSummary)).get (by decide +kernel)
def returned_left : ReadySnapshot after_left beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := [right]) (callee := left) rfl both_separated.ids
    left_finished (by decide +kernel)

theorem coherent_after_left : Coherent returned_left :=
  leave_coherent beforeSnapshot before_coherent both_separated
    (front := []) (rest := [right]) (callee := left) rfl left_finished
    (show QParamSpecSys.CallMemory.step timing program.env bothEntries
      (.leave 0 leftSummary) = some after_left by decide +kernel)

theorem transfer_left_observation : leftSummary.outputs.length = 1 ∧
    returned_left.outside.length = 3 ∧ returned_left.locals.length = 1 ∧
    beforePhysical.live.length = 4 ∧ beforePhysical.peak = 8 := by decide +kernel

def after_right := (QParamSpecSys.CallMemory.step timing program.env bothEntries
  (.leave 1 rightSummary)).get (by decide +kernel)
def returned_right : ReadySnapshot after_right beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := [left]) (rest := []) (callee := right) rfl both_separated.ids
    right_finished (by decide +kernel)

theorem coherent_after_right : Coherent returned_right :=
  leave_coherent beforeSnapshot before_coherent both_separated
    (front := [left]) (rest := []) (callee := right) rfl right_finished
    (show QParamSpecSys.CallMemory.step timing program.env bothEntries
      (.leave 1 rightSummary) = some after_right by decide +kernel)

theorem transfer_right_observation : rightSummary.outputs.length = 1 ∧
    returned_right.outside.length = 3 ∧ returned_right.locals.length = 1 ∧
    beforePhysical.live.length = 4 ∧ beforePhysical.peak = 8 := by decide +kernel

#verify_clean hand_observation
#verify_clean initialSnapshot
#verify_clean constructed_entries
#verify_clean left_finished
#verify_clean right_finished
#verify_clean actual_source_prefix
#verify_clean beforeSnapshot
#verify_clean before_coherent
#verify_clean both_separated
#verify_clean returned_left
#verify_clean coherent_after_left
#verify_clean transfer_left_observation
#verify_clean returned_right
#verify_clean coherent_after_right
#verify_clean transfer_right_observation

end magic_outputs

end FormalRV.Examples.CallBoundary
