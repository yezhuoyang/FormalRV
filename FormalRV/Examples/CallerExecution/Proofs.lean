import FormalRV.QParamSpecSys.CallExecution.CallCallerSnapshot
import FormalRV.QParamSpecSys.CallExecution.CallEntryExecution
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract

namespace FormalRV.Examples.CallerExecution
open QParamSpecSys FormalRV.System.SysProg
open CallMemoryReturn CallMemoryRefinement CallBoundaryCoherence
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace active_private
sys_certify_scheduled_resources from "FormalRV/Examples/CallerExecution/active_private.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 4100 := by
  decide +kernel

def inputs := VerifiedResources.dataInputs 2
def rootInitial := QParamSpecSys.CallMemory.initial inputs
def sourceOps := CallLifetimeContract.ordered program.env certificate.execution.region.ops
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 0)
  rootInitial).get (by decide +kernel)
def physicalEntry := (Lifetimes.run timing program.env (sourceOps.take 0)
  rootInitial.outside).get (by decide +kernel)
def entrySnapshot : ReadySnapshot beforeEntry physicalEntry :=
  ⟨[], by decide +kernel, physicalEntry.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
theorem entry_memory_observation : physicalEntry.peak = 2 ∧
    (⟨(.data, 0), 0⟩ : Lifetimes.Lease) ∈ physicalEntry.live := by decide +kernel
#verify_clean entry_memory_observation

def summary := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def active := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 0 summary)).get (by decide +kernel)
def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops

theorem before_entry_separated : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated inputs (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 0)
      rootInitial = some beforeEntry by decide +kernel)
theorem before_entry_locked : CallBorrowedLocks.Locked beforeEntry :=
  CallBorrowedLocks.run_locked (CallBorrowedLocks.initial_locked inputs)
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 0)
      rootInitial = some beforeEntry by decide +kernel)

theorem entry_constructs_every_body_prefix :
    ∃ callee : LocalSnapshot, ∃ result : ReadySnapshot active physicalEntry,
      callee.frame = (0, summary) ∧ result.locals = entrySnapshot.locals ++ [callee] ∧
      result.outside = entrySnapshot.outside ∧ Coherent result ∧
      CallMemorySeparation.Separated active ∧ CallBorrowedLocks.Locked active ∧
      callee.localState.live.length = callee.localState.peak ∧
      callee.localState.peak = summary.borrowed.length ∧
      (∀ front rest, localOps = front ++ rest →
        ∃ reference actual,
          Lifetimes.run timing program.env front (Lifetimes.initial summary.borrowed) =
            some reference ∧
          Lifetimes.run timing program.env front callee.localState = some actual ∧
          actual.peak = max callee.localState.peak reference.peak ∧
          reference.peak ≤ storage.budget.qubits ∧
          (actual.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
          CallLifetimeContract.retained summary.borrowed actual =
            CallLifetimeContract.retained summary.borrowed reference) :=
  CallEntryExecution.enter_prefixes storage (by decide +kernel) (by decide +kernel)
    entrySnapshot (by intro callee member; simp [entrySnapshot] at member)
    before_entry_separated before_entry_locked
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 0 summary) = some active by decide +kernel) (by decide +kernel)

def localBefore := (Lifetimes.run timing program.env (localOps.take 2)
  (Lifetimes.initial summary.borrowed)).get (by decide +kernel)
def callee : LocalSnapshot :=
  ⟨0, summary, localBefore, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
def finalCallee := of_contract_finish 0 summary storage
  (by decide +kernel) (by decide +kernel)
def initialSegment := sourceOps.take 2
def physicalBefore := (Lifetimes.run timing program.env initialSegment rootInitial.outside).get
  (by decide +kernel)
def snapshot : ReadySnapshot active physicalBefore :=
  ⟨[callee], by decide +kernel,
    (physicalBefore.live.filter (fun lease ↦ lease.key.1 == .data)).reverse,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem snapshot_coherent : Coherent snapshot := by
  intro other member
  have equal : other = callee := by simpa [snapshot] using member
  subst other
  constructor
  · unfold CallBorrowedView.Agrees; decide +kernel
  · unfold CallBorrowedView.CoversPrivate; decide +kernel

theorem active_separated : CallMemorySeparation.Separated active :=
  CallMemorySeparation.step_separated before_entry_separated
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 0 summary) = some active by decide +kernel)
theorem active_locked : CallBorrowedLocks.Locked active :=
  CallBorrowedLocks.step_locked before_entry_locked
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 0 summary) = some active by decide +kernel)

def callerOps := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .primitive op => some op
  | .call _ => none).drop 0).take 4

def afterCaller := (QParamSpecSys.CallMemory.run timing program.env
  (callerOps.map QParamSpecSys.CallMemory.Event.primitive) active).get (by decide +kernel)
def callerFinal := (Lifetimes.run timing program.env callerOps physicalBefore).get
  (by decide +kernel)
def releaseOp := (localOps.drop 2).head?.get (by decide +kernel)
def afterRelease := Lifetimes.advance timing program.env callerFinal releaseOp

def returned := (QParamSpecSys.CallMemory.step timing program.env afterCaller
  (.leave 0 summary)).get (by decide +kernel)
def lastOp := sourceOps.getLast (by decide +kernel)
def finalReserved := (QParamSpecSys.CallMemory.step timing program.env returned
  (.primitive lastOp)).get (by decide +kernel)

theorem caller_segment_constructed : ∃ finalState : Lifetimes.Ledger,
    ∃ result : ReadySnapshot afterCaller finalState,
      Lifetimes.run timing program.env callerOps physicalBefore = some finalState ∧
      result.locals = snapshot.locals ∧ Coherent result ∧
      CallMemorySeparation.Separated afterCaller ∧ CallBorrowedLocks.Locked afterCaller ∧
      finalState.peak ≤ max physicalBefore.peak afterCaller.peak :=
  CallCallerSnapshot.run_preserves snapshot snapshot_coherent active_separated active_locked
    (show QParamSpecSys.CallMemory.run timing program.env
      (callerOps.map QParamSpecSys.CallMemory.Event.primitive) active = some afterCaller by
        decide +kernel) (by decide +kernel)

theorem source_decomposition : sourceOps = initialSegment ++ callerOps ++ [releaseOp, lastOp] := by
  decide +kernel

theorem composed_physical_execution : ∃ finalState : Lifetimes.Ledger,
    ∃ result : ReadySnapshot finalReserved finalState,
      Lifetimes.run timing program.env sourceOps rootInitial.outside = some finalState ∧
      result.locals = [] ∧ Coherent result ∧ finalState.peak ≤ 4 := by
  obtain ⟨middle, callerSnapshot, callerRun, locals, coherent, separated, locked, _⟩ :=
    caller_segment_constructed
  have same : middle = callerFinal := Option.some.inj (callerRun.symm.trans
    (show Lifetimes.run timing program.env callerOps physicalBefore = some callerFinal by
      decide +kernel))
  subst middle
  obtain ⟨releasedSnapshot, releasedRun, releasedLocals, _, releasedCoherent, _⟩ :=
    CallInternalSnapshot.step_preserves callerSnapshot separated locked
      (front := []) (rest := []) (callee := callee) (next := finalCallee)
      locals (by decide +kernel)
      (fun localState member ↦ (coherent localState member).1)
      (fun localState member ↦ (coherent localState member).2)
      (by unfold CallBorrowedView.CoversPrivate; decide +kernel)
      (show Lifetimes.step timing program.env callee.localState releaseOp =
        some finalCallee.localState by decide +kernel)
      (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have finished : Finished finalCallee :=
    of_contract_finish_finished 0 summary storage
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have leaveAccepted : QParamSpecSys.CallMemory.step timing program.env afterCaller
      (.leave finalCallee.id finalCallee.summary) = some returned := by decide +kernel
  let returnedSnapshot := releasedSnapshot.leave releasedLocals separated.ids finished leaveAccepted
  have returnedCoherent := leave_coherent releasedSnapshot releasedCoherent separated
    releasedLocals finished leaveAccepted
  obtain ⟨result, finalRun, finalLocals, finalCoherent, _, _, finalBound⟩ :=
    CallCallerSnapshot.step_preserves returnedSnapshot returnedCoherent
      (CallMemorySeparation.step_separated separated leaveAccepted)
      (CallBorrowedLocks.step_locked locked leaveAccepted)
      (show QParamSpecSys.CallMemory.step timing program.env returned
        (.primitive lastOp) = some finalReserved by decide +kernel) (by decide +kernel)
  refine ⟨_, result, ?_, finalLocals, finalCoherent, finalBound.trans ?_⟩
  · rw [source_decomposition, Lifetimes.run_append, Lifetimes.run_append]
    have initialRun : Lifetimes.run timing program.env initialSegment rootInitial.outside =
        some physicalBefore := by decide +kernel
    simp only [initialRun, Option.bind_some, callerRun, Lifetimes.run, releasedRun, finalRun]
  · decide +kernel

#verify_clean hand_observation
#verify_clean before_entry_separated
#verify_clean before_entry_locked
#verify_clean entry_constructs_every_body_prefix
#verify_clean snapshot
#verify_clean snapshot_coherent
#verify_clean active_separated
#verify_clean active_locked
#verify_clean caller_segment_constructed
#verify_clean source_decomposition
#verify_clean composed_physical_execution
end active_private

namespace historical_peak
sys_certify_scheduled_resources from "FormalRV/Examples/CallerExecution/historical_peak.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 7 5100 := by
  decide +kernel

def inputs := VerifiedResources.dataInputs 2
def rootInitial := QParamSpecSys.CallMemory.initial inputs
def sourceOps := CallLifetimeContract.ordered program.env certificate.execution.region.ops
def beforeEntry := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 3)
  rootInitial).get (by decide +kernel)
def physicalEntry := (Lifetimes.run timing program.env (sourceOps.take 3)
  rootInitial.outside).get (by decide +kernel)
def entrySnapshot : ReadySnapshot beforeEntry physicalEntry :=
  ⟨[], by decide +kernel, physicalEntry.live, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
theorem entry_memory_observation : physicalEntry.peak = 7 ∧
    (⟨(.data, 0), 1000⟩ : Lifetimes.Lease) ∈ physicalEntry.live := by decide +kernel
#verify_clean entry_memory_observation

def summary := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)
def active := (QParamSpecSys.CallMemory.step timing program.env beforeEntry
  (.enter 3 summary)).get (by decide +kernel)
def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "work" [.lit 0, .lit 0] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "work"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)
def localOps := CallLifetimeContract.ordered program.env sourceCall.ops

theorem before_entry_separated : CallMemorySeparation.Separated beforeEntry :=
  CallMemorySeparation.run_separated
    (CallMemorySeparation.initial_separated inputs (by decide +kernel))
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 3)
      rootInitial = some beforeEntry by decide +kernel)
theorem before_entry_locked : CallBorrowedLocks.Locked beforeEntry :=
  CallBorrowedLocks.run_locked (CallBorrowedLocks.initial_locked inputs)
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 3)
      rootInitial = some beforeEntry by decide +kernel)

theorem entry_constructs_every_body_prefix :
    ∃ callee : LocalSnapshot, ∃ result : ReadySnapshot active physicalEntry,
      callee.frame = (3, summary) ∧ result.locals = entrySnapshot.locals ++ [callee] ∧
      result.outside = entrySnapshot.outside ∧ Coherent result ∧
      CallMemorySeparation.Separated active ∧ CallBorrowedLocks.Locked active ∧
      callee.localState.live.length = callee.localState.peak ∧
      callee.localState.peak = summary.borrowed.length ∧
      (∀ front rest, localOps = front ++ rest →
        ∃ reference actual,
          Lifetimes.run timing program.env front (Lifetimes.initial summary.borrowed) =
            some reference ∧
          Lifetimes.run timing program.env front callee.localState = some actual ∧
          actual.peak = max callee.localState.peak reference.peak ∧
          reference.peak ≤ storage.budget.qubits ∧
          (actual.live.map Lifetimes.Lease.key).Perm (reference.live.map Lifetimes.Lease.key) ∧
          CallLifetimeContract.retained summary.borrowed actual =
            CallLifetimeContract.retained summary.borrowed reference) :=
  CallEntryExecution.enter_prefixes storage (by decide +kernel) (by decide +kernel)
    entrySnapshot (by intro callee member; simp [entrySnapshot] at member)
    before_entry_separated before_entry_locked
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 3 summary) = some active by decide +kernel) (by decide +kernel)

def localBefore := (Lifetimes.run timing program.env (localOps.take 2)
  (Lifetimes.initial summary.borrowed)).get (by decide +kernel)
def callee : LocalSnapshot :=
  ⟨3, summary, localBefore, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
def finalCallee := of_contract_finish 3 summary storage
  (by decide +kernel) (by decide +kernel)
def initialSegment := sourceOps.take 5
def physicalBefore := (Lifetimes.run timing program.env initialSegment rootInitial.outside).get
  (by decide +kernel)
def snapshot : ReadySnapshot active physicalBefore :=
  ⟨[callee], by decide +kernel,
    (physicalBefore.live.filter (fun lease ↦ lease.key.1 == .data)).reverse,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem snapshot_coherent : Coherent snapshot := by
  intro other member
  have equal : other = callee := by simpa [snapshot] using member
  subst other
  constructor
  · unfold CallBorrowedView.Agrees; decide +kernel
  · unfold CallBorrowedView.CoversPrivate; decide +kernel

theorem active_separated : CallMemorySeparation.Separated active :=
  CallMemorySeparation.step_separated before_entry_separated
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 3 summary) = some active by decide +kernel)
theorem active_locked : CallBorrowedLocks.Locked active :=
  CallBorrowedLocks.step_locked before_entry_locked
    (show QParamSpecSys.CallMemory.step timing program.env beforeEntry
      (.enter 3 summary) = some active by decide +kernel)

def callerOps := ((source_services.block.actions.filterMap fun action ↦ match action with
  | .primitive op => some op
  | .call _ => none).drop 3).take 4

def afterCaller := (QParamSpecSys.CallMemory.run timing program.env
  (callerOps.map QParamSpecSys.CallMemory.Event.primitive) active).get (by decide +kernel)
def callerFinal := (Lifetimes.run timing program.env callerOps physicalBefore).get
  (by decide +kernel)
def releaseOp := (localOps.drop 2).head?.get (by decide +kernel)
def afterRelease := Lifetimes.advance timing program.env callerFinal releaseOp

def returned := (QParamSpecSys.CallMemory.step timing program.env afterCaller
  (.leave 3 summary)).get (by decide +kernel)
def lastOp := sourceOps.getLast (by decide +kernel)
def finalReserved := (QParamSpecSys.CallMemory.step timing program.env returned
  (.primitive lastOp)).get (by decide +kernel)

theorem caller_segment_constructed : ∃ finalState : Lifetimes.Ledger,
    ∃ result : ReadySnapshot afterCaller finalState,
      Lifetimes.run timing program.env callerOps physicalBefore = some finalState ∧
      result.locals = snapshot.locals ∧ Coherent result ∧
      CallMemorySeparation.Separated afterCaller ∧ CallBorrowedLocks.Locked afterCaller ∧
      finalState.peak ≤ max physicalBefore.peak afterCaller.peak :=
  CallCallerSnapshot.run_preserves snapshot snapshot_coherent active_separated active_locked
    (show QParamSpecSys.CallMemory.run timing program.env
      (callerOps.map QParamSpecSys.CallMemory.Event.primitive) active = some afterCaller by
        decide +kernel) (by decide +kernel)

theorem source_decomposition : sourceOps = initialSegment ++ callerOps ++ [releaseOp, lastOp] := by
  decide +kernel

theorem composed_physical_execution : ∃ finalState : Lifetimes.Ledger,
    ∃ result : ReadySnapshot finalReserved finalState,
      Lifetimes.run timing program.env sourceOps rootInitial.outside = some finalState ∧
      result.locals = [] ∧ Coherent result ∧ finalState.peak ≤ 7 := by
  obtain ⟨middle, callerSnapshot, callerRun, locals, coherent, separated, locked, _⟩ :=
    caller_segment_constructed
  have same : middle = callerFinal := Option.some.inj (callerRun.symm.trans
    (show Lifetimes.run timing program.env callerOps physicalBefore = some callerFinal by
      decide +kernel))
  subst middle
  obtain ⟨releasedSnapshot, releasedRun, releasedLocals, _, releasedCoherent, _⟩ :=
    CallInternalSnapshot.step_preserves callerSnapshot separated locked
      (front := []) (rest := []) (callee := callee) (next := finalCallee)
      locals (by decide +kernel)
      (fun localState member ↦ (coherent localState member).1)
      (fun localState member ↦ (coherent localState member).2)
      (by unfold CallBorrowedView.CoversPrivate; decide +kernel)
      (show Lifetimes.step timing program.env callee.localState releaseOp =
        some finalCallee.localState by decide +kernel)
      (by decide +kernel) (by unfold List.Disjoint; decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have finished : Finished finalCallee :=
    of_contract_finish_finished 3 summary storage
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have leaveAccepted : QParamSpecSys.CallMemory.step timing program.env afterCaller
      (.leave finalCallee.id finalCallee.summary) = some returned := by decide +kernel
  let returnedSnapshot := releasedSnapshot.leave releasedLocals separated.ids finished leaveAccepted
  have returnedCoherent := leave_coherent releasedSnapshot releasedCoherent separated
    releasedLocals finished leaveAccepted
  obtain ⟨result, finalRun, finalLocals, finalCoherent, _, _, finalBound⟩ :=
    CallCallerSnapshot.step_preserves returnedSnapshot returnedCoherent
      (CallMemorySeparation.step_separated separated leaveAccepted)
      (CallBorrowedLocks.step_locked locked leaveAccepted)
      (show QParamSpecSys.CallMemory.step timing program.env returned
        (.primitive lastOp) = some finalReserved by decide +kernel) (by decide +kernel)
  refine ⟨_, result, ?_, finalLocals, finalCoherent, finalBound.trans ?_⟩
  · rw [source_decomposition, Lifetimes.run_append, Lifetimes.run_append]
    have initialRun : Lifetimes.run timing program.env initialSegment rootInitial.outside =
        some physicalBefore := by decide +kernel
    simp only [initialRun, Option.bind_some, callerRun, Lifetimes.run, releasedRun, finalRun]
  · decide +kernel

#verify_clean hand_observation
#verify_clean before_entry_separated
#verify_clean before_entry_locked
#verify_clean entry_constructs_every_body_prefix
#verify_clean snapshot
#verify_clean snapshot_coherent
#verify_clean active_separated
#verify_clean active_locked
#verify_clean caller_segment_constructed
#verify_clean source_decomposition
#verify_clean composed_physical_execution
end historical_peak

end FormalRV.Examples.CallerExecution
