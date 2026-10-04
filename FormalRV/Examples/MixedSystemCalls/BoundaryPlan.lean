import FormalRV.QParamSpecSys.SourceAssembly.MixedSourcePlan
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.MixedSystemCalls.BoundaryPlan
open FormalRV.System.SysProg QParamSpecSys MixedSourcePlan
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/boundary_release.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 64 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def label : Event → String
  | .enter _ name _ _ => "enter " ++ name
  | .leave _ name _ _ => "leave " ++ name
  | .primitive op => match op.kind with
    | .releaseAncilla _ => "release"
    | _ => "instruction"

def atReturn (events : List Event) :=
  (events.filter (fun event ↦ event.time program.env == 1000)).map label

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem release_then_nested_returns_then_caller :
    atReturn events = ["release", "leave inner", "leave outer", "instruction"] := by
  decide +kernel

theorem physical_trace_agrees : events.filterMap Event.op = ops := by decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1100 := by
  decide +kernel

def badRank : Event → Nat
  | .leave _ _ _ _ => 0
  | _ => 1

def badEvents := plan.tree.events.insertionSort fun a b ↦
  a.time program.env < b.time program.env ∨
    a.time program.env = b.time program.env ∧ badRank a ≤ badRank b

/-- A global return-first tie rank breaks the required callee release/return ordering. -/
theorem flat_return_rank_is_wrong :
    atReturn badEvents ≠ ["release", "leave inner", "leave outer", "instruction"] := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean release_then_nested_returns_then_caller
#verify_clean physical_trace_agrees
#verify_clean hand_observation
#verify_clean flat_return_rank_is_wrong
end FormalRV.Examples.MixedSystemCalls.BoundaryPlan
