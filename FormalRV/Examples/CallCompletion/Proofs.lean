import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.SourceChecks.ProgramCompletion

namespace FormalRV.Examples.CallCompletion
open QParamSpecSys SourceCompletion FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace empty_call
sys_certify_scheduled_resources from "FormalRV/Examples/CallCompletion/empty_call.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 0 0 := by decide +kernel
def callee := (program.gadgets.find? (fun g ↦ g.name == "wait")).get (by decide +kernel)
theorem return_event : Event timing program.gadgets program.witness [] 0 program.body 1500 := by
  exact .callReturn (gadget := callee) (by decide +kernel)
theorem source_return_bound : 1500 ≤ budget.runtimeNs :=
  source_completion.all_events_finish return_event
theorem too_small_refused :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      1499 = false := by
  decide +kernel
#verify_clean hand_observation
#verify_clean return_event
#verify_clean source_return_bound
#verify_clean too_small_refused
end empty_call

namespace nested_empty
sys_certify_scheduled_resources from "FormalRV/Examples/CallCompletion/nested_empty.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 0 0 := by decide +kernel
def callee := (program.gadgets.find? (fun g ↦ g.name == "outer")).get (by decide +kernel)
def child := (program.gadgets.find? (fun g ↦ g.name == "wait")).get (by decide +kernel)
theorem return_event : Event timing program.gadgets program.witness [] 0 program.body 3000 := by
  exact .callReturn (gadget := callee) (by decide +kernel)
theorem child_event : Event timing program.gadgets program.witness [] 0 program.body 2500 := by
  exact .callBody (gadget := callee) (by decide +kernel)
    (.callReturn (gadget := child) (by decide +kernel))
theorem source_return_bound : 3000 ≤ budget.runtimeNs :=
  source_completion.all_events_finish return_event
theorem too_small_refused :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      2999 = false := by
  decide +kernel
def shortParent := program.gadgets.map (fun g ↦
  if g.name == "outer" then {g with span := ⟨.lit 1000, .ns⟩} else g)
theorem child_outliving_parent_refused :
    check timing shortParent program.witness specFields 64 [] [] 0 program.body 3000 = false := by
  decide +kernel
#verify_clean hand_observation
#verify_clean return_event
#verify_clean child_event
#verify_clean source_return_bound
#verify_clean too_small_refused
#verify_clean child_outliving_parent_refused
end nested_empty

namespace loop_empty
sys_certify_scheduled_resources from "FormalRV/Examples/CallCompletion/loop_empty.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 0 0 := by decide +kernel
def callee := (program.gadgets.find? (fun g ↦ g.name == "wait")).get (by decide +kernel)
theorem return_event : Event timing program.gadgets program.witness [] 0 program.body 4100 := by
  exact .loop (j := 3) (by decide +kernel)
    (.callReturn (gadget := callee) (by decide +kernel))
theorem source_return_bound : 4100 ≤ budget.runtimeNs :=
  source_completion.all_events_finish return_event
theorem too_small_refused :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      4099 = false := by
  decide +kernel
#verify_clean hand_observation
#verify_clean return_event
#verify_clean source_return_bound
#verify_clean too_small_refused
end loop_empty

namespace parameter_span
sys_certify_scheduled_resources from "FormalRV/Examples/CallCompletion/parameter_span.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 0 0 := by decide +kernel
def callee := (program.gadgets.find? (fun g ↦ g.name == "wait")).get (by decide +kernel)
theorem return_event : Event timing program.gadgets program.witness [] 0 program.body 1700 := by
  exact .callReturn (gadget := callee) (by decide +kernel)
theorem source_return_bound : 1700 ≤ budget.runtimeNs :=
  source_completion.all_events_finish return_event
theorem too_small_refused :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      1699 = false := by
  decide +kernel
def shortSpec := specFields.map (fun pair ↦
  if pair.1 == "wait_runtime_ns_max" then (pair.1, 1000) else pair)
theorem callee_budget_refused :
    check timing program.gadgets program.witness shortSpec 64 [] [] 0 program.body
      1700 = false := by
  decide +kernel
#verify_clean hand_observation
#verify_clean return_event
#verify_clean source_return_bound
#verify_clean too_small_refused
#verify_clean callee_budget_refused
end parameter_span

namespace late_return
sys_certify_scheduled_resources from "FormalRV/Examples/CallCompletion/late_return.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 600 := by decide +kernel
def callee := (program.gadgets.find? (fun g ↦ g.name == "pulse")).get (by decide +kernel)
theorem return_event : Event timing program.gadgets program.witness [] 0 program.body 1500 := by
  exact .callReturn (gadget := callee) (by decide +kernel)
theorem source_return_bound : 1500 ≤ budget.runtimeNs :=
  source_completion.all_events_finish return_event
theorem too_small_refused :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      1499 = false := by
  decide +kernel
theorem primitive_finish_is_insufficient :
    check timing program.gadgets program.witness specFields 64 [] [] 0 program.body
      600 = false := by
  decide +kernel
theorem program_bounds :
    certificate.execution.region.ledger.peak ≤ budget.qubits ∧
      certificate.execution.region.ledger.peak ≤ supply.qubits ∧
      ∀ finish, Event timing program.gadgets program.witness [] 0 program.body finish →
        finish ≤ budget.runtimeNs :=
  ProgramCompletion.scheduled_upper_bounds certificate source_completion
#verify_clean hand_observation
#verify_clean return_event
#verify_clean source_return_bound
#verify_clean too_small_refused
#verify_clean primitive_finish_is_insufficient
#verify_clean program_bounds
end late_return

end FormalRV.Examples.CallCompletion
