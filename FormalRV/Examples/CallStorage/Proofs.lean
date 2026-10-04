import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.CallLeases.CallMemoryReturn

namespace FormalRV.Examples.CallStorage
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace returned_ancilla
sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/returned_ancilla.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 1000 := by
  decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "prepare" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "prepare"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "prepare" [.lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 1 ∧ storage.returned = 1 := by
  decide +kernel

theorem all_prefixes {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    middle.live.length ≤ storage.budget.qubits := storage.prefix_bound partition ran

def foreign : List Lifetimes.Lease := []
theorem disjoint : LifetimeFraming.apart program.env foreign
    (CallLifetimeContract.ordered program.env sourceCall.ops) := by
  unfold LifetimeFraming.apart
  decide +kernel

theorem caller_frame (priorPeak : Nat) :
    ∃ result, Lifetimes.run timing program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign
        (Lifetimes.initial (CallLifetimeContract.borrowed program.env
          (CallLifetimeContract.ordered program.env sourceCall.ops))))) = some result ∧
      result.live = foreign ++ storage.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + storage.budget.qubits) :=
  storage.framed foreign disjoint priorPeak

#verify_clean hand_observation
#verify_clean local_source
#verify_clean local_observation
#verify_clean all_prefixes
#verify_clean disjoint
#verify_clean caller_frame
def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)

def completed := CallMemoryReturn.of_contract_finish 0 exported storage
  (by decide +kernel) (by decide +kernel)

theorem completed_contract : CallMemoryReturn.Finished completed :=
  CallMemoryReturn.of_contract_finish_finished 0 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def beforePhysical := LifetimeFraming.framed foreign storage.ledger

theorem actual_callee_return_state : Lifetimes.run timing program.env
    (CallLifetimeContract.ordered program.env sourceCall.ops)
    (LifetimeFraming.framed foreign (Lifetimes.initial
      (SourceServices.localInputs program.env sourceCall.ops))) = some beforePhysical :=
  LifetimeFraming.run_framed storage.lifetime disjoint

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
  (source_services.totals.data.eval program.env))
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  rootInitial).get (by decide +kernel)
def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 exported)).get (by decide +kernel)

def callerLeases := foreign ++ storage.ledger.live.filter
  (fun lease ↦ exported.borrowed.contains lease.key)

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[completed], by decide +kernel, callerLeases, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      rootInitial = some beforeReturn by decide +kernel)

def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) rfl unique_frame_ids completed_contract
    (by decide +kernel)

theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env)
    beforeSnapshot (front := []) (rest := []) rfl
    unique_frame_ids completed_contract (by decide +kernel) (by decide +kernel)

theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 1 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 1 := by decide +kernel

theorem returned_outputs_usable : ∀ output ∈ completed.summary.outputs,
    Lifetimes.available beforePhysical completed.summary.finish output.key = true :=
  CallMemoryReturn.returned_outputs_available beforeSnapshot (by simp [beforeSnapshot])
    completed_contract

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 exported) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ afterSnapshot.toSnapshot
  decide +kernel

#verify_clean completed_contract
#verify_clean actual_callee_return_state
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean returned_outputs_usable
#verify_clean second_return_refused
#verify_clean returned_source_capacity
end returned_ancilla

namespace returned_magic
sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/returned_magic.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 6000 := by
  decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "produceMagic" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "produceMagic"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "produceMagic" [.lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 3 ∧ storage.returned = 1 := by
  decide +kernel

theorem all_prefixes {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    middle.live.length ≤ storage.budget.qubits := storage.prefix_bound partition ran

def foreign : List Lifetimes.Lease := []
theorem disjoint : LifetimeFraming.apart program.env foreign
    (CallLifetimeContract.ordered program.env sourceCall.ops) := by
  unfold LifetimeFraming.apart
  decide +kernel

theorem caller_frame (priorPeak : Nat) :
    ∃ result, Lifetimes.run timing program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign
        (Lifetimes.initial (CallLifetimeContract.borrowed program.env
          (CallLifetimeContract.ordered program.env sourceCall.ops))))) = some result ∧
      result.live = foreign ++ storage.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + storage.budget.qubits) :=
  storage.framed foreign disjoint priorPeak

#verify_clean hand_observation
#verify_clean local_source
#verify_clean local_observation
#verify_clean all_prefixes
#verify_clean disjoint
#verify_clean caller_frame
def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)

def completed := CallMemoryReturn.of_contract_finish 0 exported storage
  (by decide +kernel) (by decide +kernel)

theorem completed_contract : CallMemoryReturn.Finished completed :=
  CallMemoryReturn.of_contract_finish_finished 0 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def beforePhysical := LifetimeFraming.framed foreign storage.ledger

theorem actual_callee_return_state : Lifetimes.run timing program.env
    (CallLifetimeContract.ordered program.env sourceCall.ops)
    (LifetimeFraming.framed foreign (Lifetimes.initial
      (SourceServices.localInputs program.env sourceCall.ops))) = some beforePhysical :=
  LifetimeFraming.run_framed storage.lifetime disjoint

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
  (source_services.totals.data.eval program.env))
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  rootInitial).get (by decide +kernel)
def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 exported)).get (by decide +kernel)

def callerLeases := foreign ++ storage.ledger.live.filter
  (fun lease ↦ exported.borrowed.contains lease.key)

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[completed], by decide +kernel, callerLeases, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      rootInitial = some beforeReturn by decide +kernel)

def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) rfl unique_frame_ids completed_contract
    (by decide +kernel)

theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env)
    beforeSnapshot (front := []) (rest := []) rfl
    unique_frame_ids completed_contract (by decide +kernel) (by decide +kernel)

theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 3 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 1 := by decide +kernel

theorem returned_outputs_usable : ∀ output ∈ completed.summary.outputs,
    Lifetimes.available beforePhysical completed.summary.finish output.key = true :=
  CallMemoryReturn.returned_outputs_available beforeSnapshot (by simp [beforeSnapshot])
    completed_contract

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 exported) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ afterSnapshot.toSnapshot
  decide +kernel

#verify_clean completed_contract
#verify_clean actual_callee_return_state
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean returned_outputs_usable
#verify_clean second_return_refused
#verify_clean returned_source_capacity
def earlyPhysical := (Lifetimes.run timing program.env
  ((CallLifetimeContract.ordered program.env sourceCall.ops).take 2)
  (Lifetimes.initial (SourceServices.localInputs program.env sourceCall.ops))).get
    (by decide +kernel)

def earlySnapshot : CallMemoryRefinement.LocalSnapshot :=
  {completed with
    localState := earlyPhysical
    privateBound := by decide +kernel
    peakBound := by decide +kernel
    localUnique := by decide +kernel
    borrowedPresent := by decide +kernel}

theorem workspace_must_be_released : ¬CallMemoryReturn.Finished earlySnapshot := by
  intro finished
  have sizes : (CallMemoryReturn.privateLeases earlySnapshot).length = 3 ∧
      earlySnapshot.summary.outputs.length = 1 := by decide +kernel
  have same := congrArg List.length finished.outputs
  omega

#verify_clean workspace_must_be_released
end returned_magic

namespace private_pair
sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/private_pair.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1000 := by
  decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pair" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "pair"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "pair" [.lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 2 ∧ storage.returned = 0 := by
  decide +kernel

theorem all_prefixes {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    middle.live.length ≤ storage.budget.qubits := storage.prefix_bound partition ran

def foreign : List Lifetimes.Lease := [⟨(.data, 0), 0⟩, ⟨(.data, 1), 0⟩]
theorem disjoint : LifetimeFraming.apart program.env foreign
    (CallLifetimeContract.ordered program.env sourceCall.ops) := by
  unfold LifetimeFraming.apart
  decide +kernel

theorem caller_frame (priorPeak : Nat) :
    ∃ result, Lifetimes.run timing program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign
        (Lifetimes.initial (CallLifetimeContract.borrowed program.env
          (CallLifetimeContract.ordered program.env sourceCall.ops))))) = some result ∧
      result.live = foreign ++ storage.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + storage.budget.qubits) :=
  storage.framed foreign disjoint priorPeak

#verify_clean hand_observation
#verify_clean local_source
#verify_clean local_observation
#verify_clean all_prefixes
#verify_clean disjoint
#verify_clean caller_frame
def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)

def completed := CallMemoryReturn.of_contract_finish 0 exported storage
  (by decide +kernel) (by decide +kernel)

theorem completed_contract : CallMemoryReturn.Finished completed :=
  CallMemoryReturn.of_contract_finish_finished 0 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def beforePhysical := LifetimeFraming.framed foreign storage.ledger

theorem actual_callee_return_state : Lifetimes.run timing program.env
    (CallLifetimeContract.ordered program.env sourceCall.ops)
    (LifetimeFraming.framed foreign (Lifetimes.initial
      (SourceServices.localInputs program.env sourceCall.ops))) = some beforePhysical :=
  LifetimeFraming.run_framed storage.lifetime disjoint

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
  (source_services.totals.data.eval program.env))
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  rootInitial).get (by decide +kernel)
def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 exported)).get (by decide +kernel)

def callerLeases := foreign ++ storage.ledger.live.filter
  (fun lease ↦ exported.borrowed.contains lease.key)

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[completed], by decide +kernel, callerLeases, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      rootInitial = some beforeReturn by decide +kernel)

def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) rfl unique_frame_ids completed_contract
    (by decide +kernel)

theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env)
    beforeSnapshot (front := []) (rest := []) rfl
    unique_frame_ids completed_contract (by decide +kernel) (by decide +kernel)

theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 4 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 2 := by decide +kernel

theorem returned_outputs_usable : ∀ output ∈ completed.summary.outputs,
    Lifetimes.available beforePhysical completed.summary.finish output.key = true :=
  CallMemoryReturn.returned_outputs_available beforeSnapshot (by simp [beforeSnapshot])
    completed_contract

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 exported) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ afterSnapshot.toSnapshot
  decide +kernel

#verify_clean completed_contract
#verify_clean actual_callee_return_state
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean returned_outputs_usable
#verify_clean second_return_refused
#verify_clean returned_source_capacity
end private_pair

namespace borrowed_data
sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/borrowed_data.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 100 := by
  decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "pulse"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 1 ∧ storage.returned = 0 := by
  decide +kernel

theorem all_prefixes {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    middle.live.length ≤ storage.budget.qubits := storage.prefix_bound partition ran

def foreign : List Lifetimes.Lease := [⟨(.data, 1), 0⟩, ⟨(.data, 2), 0⟩]
theorem disjoint : LifetimeFraming.apart program.env foreign
    (CallLifetimeContract.ordered program.env sourceCall.ops) := by
  unfold LifetimeFraming.apart
  decide +kernel

theorem caller_frame (priorPeak : Nat) :
    ∃ result, Lifetimes.run timing program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign
        (Lifetimes.initial (CallLifetimeContract.borrowed program.env
          (CallLifetimeContract.ordered program.env sourceCall.ops))))) = some result ∧
      result.live = foreign ++ storage.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + storage.budget.qubits) :=
  storage.framed foreign disjoint priorPeak

#verify_clean hand_observation
#verify_clean local_source
#verify_clean local_observation
#verify_clean all_prefixes
#verify_clean disjoint
#verify_clean caller_frame
def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)

def completed := CallMemoryReturn.of_contract_finish 0 exported storage
  (by decide +kernel) (by decide +kernel)

theorem completed_contract : CallMemoryReturn.Finished completed :=
  CallMemoryReturn.of_contract_finish_finished 0 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def beforePhysical := LifetimeFraming.framed foreign storage.ledger

theorem actual_callee_return_state : Lifetimes.run timing program.env
    (CallLifetimeContract.ordered program.env sourceCall.ops)
    (LifetimeFraming.framed foreign (Lifetimes.initial
      (SourceServices.localInputs program.env sourceCall.ops))) = some beforePhysical :=
  LifetimeFraming.run_framed storage.lifetime disjoint

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
  (source_services.totals.data.eval program.env))
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  rootInitial).get (by decide +kernel)
def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 exported)).get (by decide +kernel)

def callerLeases := foreign ++ storage.ledger.live.filter
  (fun lease ↦ exported.borrowed.contains lease.key)

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[completed], by decide +kernel, callerLeases, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      rootInitial = some beforeReturn by decide +kernel)

def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) rfl unique_frame_ids completed_contract
    (by decide +kernel)

theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env)
    beforeSnapshot (front := []) (rest := []) rfl
    unique_frame_ids completed_contract (by decide +kernel) (by decide +kernel)

theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 3 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 3 := by decide +kernel

theorem returned_outputs_usable : ∀ output ∈ completed.summary.outputs,
    Lifetimes.available beforePhysical completed.summary.finish output.key = true :=
  CallMemoryReturn.returned_outputs_available beforeSnapshot (by simp [beforeSnapshot])
    completed_contract

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 exported) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ afterSnapshot.toSnapshot
  decide +kernel

#verify_clean completed_contract
#verify_clean actual_callee_return_state
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean returned_outputs_usable
#verify_clean second_return_refused
#verify_clean returned_source_capacity
end borrowed_data

namespace nested_return
sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/nested_return.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 1100 := by
  decide +kernel

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "outer" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def storage := (CallLifetimeContract.certify timing program.env specFields "outer"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "outer" [.lit 0] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_observation : storage.ledger.peak = 1 ∧ storage.returned = 0 := by
  decide +kernel

theorem all_prefixes {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    middle.live.length ≤ storage.budget.qubits := storage.prefix_bound partition ran

def foreign : List Lifetimes.Lease := []
theorem disjoint : LifetimeFraming.apart program.env foreign
    (CallLifetimeContract.ordered program.env sourceCall.ops) := by
  unfold LifetimeFraming.apart
  decide +kernel

theorem caller_frame (priorPeak : Nat) :
    ∃ result, Lifetimes.run timing program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)
      (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign
        (Lifetimes.initial (CallLifetimeContract.borrowed program.env
          (CallLifetimeContract.ordered program.env sourceCall.ops))))) = some result ∧
      result.live = foreign ++ storage.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + storage.budget.qubits) :=
  storage.framed foreign disjoint priorPeak

#verify_clean hand_observation
#verify_clean local_source
#verify_clean local_observation
#verify_clean all_prefixes
#verify_clean disjoint
#verify_clean caller_frame
def exported := (source_services.block.actions.filterMap fun action ↦ match action with
  | .call summary => some summary
  | .primitive _ => none).head?.get (by decide +kernel)

def completed := CallMemoryReturn.of_contract_finish 0 exported storage
  (by decide +kernel) (by decide +kernel)

theorem completed_contract : CallMemoryReturn.Finished completed :=
  CallMemoryReturn.of_contract_finish_finished 0 exported storage
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def beforePhysical := LifetimeFraming.framed foreign storage.ledger

theorem actual_callee_return_state : Lifetimes.run timing program.env
    (CallLifetimeContract.ordered program.env sourceCall.ops)
    (LifetimeFraming.framed foreign (Lifetimes.initial
      (SourceServices.localInputs program.env sourceCall.ops))) = some beforePhysical :=
  LifetimeFraming.run_framed storage.lifetime disjoint

def rootInitial := QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
  (source_services.totals.data.eval program.env))
def beforeReturn := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
  rootInitial).get (by decide +kernel)
def afterReturn := (QParamSpecSys.CallMemory.step timing program.env beforeReturn
  (.leave 0 exported)).get (by decide +kernel)

def callerLeases := foreign ++ storage.ledger.live.filter
  (fun lease ↦ exported.borrowed.contains lease.key)

def beforeSnapshot : CallMemoryReturn.ReadySnapshot beforeReturn beforePhysical :=
  ⟨[completed], by decide +kernel, callerLeases, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem unique_frame_ids : (beforeReturn.frames.map Prod.fst).Nodup :=
  CallMemoryReturn.initial_run_ids_unique
    (show QParamSpecSys.CallMemory.run timing program.env
      ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 1)
      rootInitial = some beforeReturn by decide +kernel)

def afterSnapshot : CallMemoryReturn.ReadySnapshot afterReturn beforePhysical :=
  beforeSnapshot.leave (timing := timing) (env := program.env)
    (front := []) (rest := []) rfl unique_frame_ids completed_contract
    (by decide +kernel)

theorem return_preserves_peak : afterReturn.peak = beforeReturn.peak :=
  CallMemoryReturn.return_peak_eq (timing := timing) (env := program.env)
    beforeSnapshot (front := []) (rest := []) rfl
    unique_frame_ids completed_contract (by decide +kernel) (by decide +kernel)

theorem return_observation : QParamSpecSys.CallMemory.demand beforeReturn = 1 ∧
    QParamSpecSys.CallMemory.demand afterReturn = 0 := by decide +kernel

theorem returned_outputs_usable : ∀ output ∈ completed.summary.outputs,
    Lifetimes.available beforePhysical completed.summary.finish output.key = true :=
  CallMemoryReturn.returned_outputs_available beforeSnapshot (by simp [beforeSnapshot])
    completed_contract

theorem second_return_refused : QParamSpecSys.CallMemory.step timing program.env
    afterReturn (.leave 0 exported) = none := by decide +kernel

theorem returned_source_capacity : beforePhysical.live.length ≤ supply.qubits ∧
    beforePhysical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ afterSnapshot.toSnapshot
  decide +kernel

#verify_clean completed_contract
#verify_clean actual_callee_return_state
#verify_clean beforeSnapshot
#verify_clean unique_frame_ids
#verify_clean afterSnapshot
#verify_clean return_preserves_peak
#verify_clean return_observation
#verify_clean returned_outputs_usable
#verify_clean second_return_refused
#verify_clean returned_source_capacity
end nested_return
end FormalRV.Examples.CallStorage
