import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanClock
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Composition.ClockCompletion
import FormalRV.QParamSpecSys.SourceAssembly.SourceClockCompletion
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Nonzero loop origins and concurrent nested call scopes at an arbitrary later epoch.
The source-layout and execution proofs are transported from one admitted text fixture.
-/
namespace FormalRV.Examples.GadgetServices.ScopedOffsetProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/scoped_offset.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 64 [] [] 0 program.body).get
  (by decide +kernel)

def shifted (delta : Nat) := MixedPlanClock.block plan delta

theorem exact_source (delta : Nat) :
    MixedSourcePlan.Layout program.gadgets program.witness [] [] (0 + delta) program.body
      (shifted delta).tree := (shifted delta).layout

theorem independent_builder_agrees (delta : Nat)
    (other : MixedSourcePlan.Block program.gadgets program.witness [] [] (0 + delta) program.body) :
    other.tree = (shifted delta).tree := MixedPlanClock.agrees plan delta other

theorem nested_schedule (delta : Nat) :
    (shifted delta).tree.schedule program.env =
      (plan.tree.schedule program.env).map (MixedPlanClock.event program.env delta) :=
  MixedPlanClock.schedule program.env delta plan.tree

theorem source_order :
    StableSort.byTime (fun op ↦ op.startAt.toNs program.env) plan.tree.ops = ops :=
  by decide +kernel

theorem exact_physical_trace (delta : Nat) :
    StableSort.byTime (fun op ↦ op.startAt.toNs program.env) (shifted delta).tree.ops =
      ops.map (ClockTranslation.operation program.env delta) := by
  change StableSort.byTime _ (MixedPlanClock.tree program.env delta plan.tree).ops = _
  rw [MixedPlanClock.operations, MixedPlanClock.physical_order, source_order]

def original := ClockTranslation.ofVerified certificate.execution.region
def translated (delta : Nat) := ClockTranslation.execution delta original

theorem physical_peak (delta : Nat) : (translated delta).memoryAfter.peak ≤ 4 :=
  (translated delta).peakBound

theorem all_services (delta : Nat) (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load (source_services.block.groups.map (ClockTranslation.group delta))
      axis time ≤
      MachineContract.capacity supply axis :=
  ClockTranslation.reserved_all_times delta source_services.block.groups
    (MachineContract.capacity supply) source_services.services_fit axis time

theorem observed : TextResourceAudit.ScheduledMatches certificate 4 3500 := by decide +kernel

theorem physical_completion (delta : Nat) :
    TextResourceAudit.completionNs timing program.env
      (StableSort.byTime (fun op ↦ op.startAt.toNs program.env) (shifted delta).tree.ops) =
      3500 + delta := by
  rw [exact_physical_trace, ClockTranslation.completion timing program.env delta ops
    (by decide +kernel)]
  exact congrArg (· + delta) observed.2

theorem whole_call_deadline :
    SourceCompletion.check timing program.gadgets program.witness specFields 64 [] [] 0
      program.body 4000 = true ∧
    SourceCompletion.check timing program.gadgets program.witness specFields 64 [] [] 0
      program.body 3999 = false := by decide +kernel

theorem translated_return_deadline (delta : Nat) {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] (0 + delta)
      program.body finish) : finish ≤ 4000 + delta :=
  SourceClockCompletion.deadline
    (fun _ event ↦ SourceCompletion.check_sound whole_call_deadline.1 event) delta event

#verify_clean exact_source
#verify_clean independent_builder_agrees
#verify_clean nested_schedule
#verify_clean exact_physical_trace
#verify_clean translated
#verify_clean physical_peak
#verify_clean all_services
#verify_clean observed
#verify_clean physical_completion
#verify_clean whole_call_deadline
#verify_clean translated_return_deadline
#verify_clean vm_certificate
end FormalRV.Examples.GadgetServices.ScopedOffsetProofs
