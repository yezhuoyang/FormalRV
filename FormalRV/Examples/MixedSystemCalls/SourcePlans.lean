import FormalRV.QParamSpecSys.SourceAssembly.MixedSourcePlan
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Automatic nested plan regressions on actual parsed source files.
The construction consumes syntax and scalar witnesses. Global physical/protocol evaluation below
is an independent finite cross-check, not a theorem deriving those runs from local contracts.
-/
namespace FormalRV.Examples.MixedSystemCalls.SourcePlans
open FormalRV.System.SysProg QParamSpecSys MixedSourcePlan
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace mixed_two
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 6 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 23800 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end mixed_two

namespace mixed_three
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_three.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 6 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 35700 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end mixed_three

namespace bandwidth_tradeoff
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/bandwidth_tradeoff.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 6 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 23900 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end bandwidth_tradeoff

namespace active_private
sys_certify_scheduled_resources from "FormalRV/Examples/CallerExecution/active_private.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 4 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 4100 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end active_private

namespace historical_peak
sys_certify_scheduled_resources from "FormalRV/Examples/CallerExecution/historical_peak.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 7 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 5100 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end historical_peak

namespace parallel_nested
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 10 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 23400 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end parallel_nested

namespace staggered_nested
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/staggered_nested.sysprog"

def plan := (MixedSourcePlan.build program.gadgets program.witness 128 [] [] 0 program.body).get
  (by decide +kernel)
def events := plan.tree.schedule program.env
def plannedOps := events.filterMap Event.op

theorem exact_admitted_source :
    plan.tree.ops = source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  matches_admission source_services plan

theorem all_operations_retained : plannedOps.Perm plan.tree.ops :=
  reordered_ops (schedule_perm program.env plan.tree)

theorem chronological : (events.map (Event.time program.env)).Pairwise (· ≤ ·) := by
  decide +kernel

def memory := (Lifetimes.run timing program.env plannedOps
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)

theorem physical_observation : memory.peak = 10 ∧
    TextResourceAudit.completionNs timing program.env plannedOps = 25400 := by decide +kernel

theorem protocol_completed :
    (Protocol.check timing program.env [] (Materialize.asProgram plannedOps)).isSome = true := by
  decide +kernel

#verify_clean exact_admitted_source
#verify_clean all_operations_retained
#verify_clean chronological
#verify_clean physical_observation
#verify_clean protocol_completed
end staggered_nested

end FormalRV.Examples.MixedSystemCalls.SourcePlans
