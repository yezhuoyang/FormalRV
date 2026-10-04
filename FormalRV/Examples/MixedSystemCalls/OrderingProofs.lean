import FormalRV.Examples.MixedSystemCalls.IdentityProofs
import FormalRV.Examples.MixedSystemCalls.BoundaryPlan
import FormalRV.QParamSpecSys.SourceAssembly.NestedOrderingTransport

/-! Source actions, rather than pre-sorted events, drive certificate transport. The second
example isolates the release/return/caller tie; complete text admission remains an
independent audit.
-/
namespace FormalRV.Examples.MixedSystemCalls.OrderingProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace Mixed
open IdentityProofs

theorem source_actions :
    List.Forall₂ (IdentityTransport.ActionImage relocation
      mixed_two.program.env Relocated.program.env)
      mixed_two.source_services.block.actions Relocated.source_services.block.actions :=
  by decide +kernel

def reused_memory := IdentityTransport.memoryCertificate relocation
  mixed_two.program.env Relocated.program.env source_actions mixed_two.source_services.memory

theorem reused_peak : reused_memory.final.peak ≤ 6 := mixed_two.source_services.memoryBudget

def source_plan := (MixedSourcePlan.build mixed_two.program.gadgets mixed_two.program.witness
  64 [] [] 0 mixed_two.program.body).get (by decide +kernel)
def target_plan := (MixedSourcePlan.build Relocated.program.gadgets Relocated.program.witness
  64 [] [] 0 Relocated.program.body).get (by decide +kernel)

theorem source_tree_image :
    NestedOrderingTransport.TreeImage relocation mixed_two.program.env Relocated.program.env
      source_plan.tree target_plan.tree := by decide +kernel

theorem nested_schedule_image :
    List.Forall₂ (NestedOrderingTransport.EventImage relocation
      mixed_two.program.env Relocated.program.env)
      (source_plan.tree.schedule mixed_two.program.env)
      (target_plan.tree.schedule Relocated.program.env) :=
  NestedOrderingTransport.schedule relocation mixed_two.program.env Relocated.program.env
    source_tree_image

theorem raw_instruction_images :
    List.Forall₂ (IdentityTransport.OpImage relocation
      mixed_two.program.env Relocated.program.env) mixed_two.raw Relocated.raw := by decide +kernel

theorem physical_order_image :
    List.Forall₂ (IdentityTransport.OpImage relocation
      mixed_two.program.env Relocated.program.env) mixed_two.ops Relocated.ops := by
  have source_order : mixed_two.ops =
      StableSort.byTime (fun op ↦ op.startAt.toNs mixed_two.program.env) mixed_two.raw :=
    by decide +kernel
  have target_order : Relocated.ops =
      StableSort.byTime (fun op ↦ op.startAt.toNs Relocated.program.env) Relocated.raw :=
    by decide +kernel
  rw [source_order, target_order]
  exact IdentityTransport.operations_ordered relocation mixed_two.program.env Relocated.program.env
    raw_instruction_images

#verify_clean source_actions
#verify_clean reused_memory
#verify_clean reused_peak
#verify_clean source_tree_image
#verify_clean nested_schedule_image
#verify_clean physical_order_image
end Mixed

namespace Boundary
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/boundary_relocated.sysprog"

def relocation : IdentityTransport.Renaming := .ofIndices
  (fun reg index ↦ index + if reg = .anc then 37 else 0) (fun _ index ↦ index)
  (fun _ _ _ equal ↦ Nat.add_right_cancel equal) (fun _ _ _ equal ↦ equal)

def plan := (MixedSourcePlan.build program.gadgets program.witness
  64 [] [] 0 program.body).get (by decide +kernel)

theorem source_tree_image :
    NestedOrderingTransport.TreeImage relocation BoundaryPlan.program.env program.env
      BoundaryPlan.plan.tree plan.tree := by decide +kernel

theorem nested_schedule_image :
    List.Forall₂
      (NestedOrderingTransport.EventImage relocation BoundaryPlan.program.env program.env)
      (BoundaryPlan.plan.tree.schedule BoundaryPlan.program.env) (plan.tree.schedule program.env) :=
  NestedOrderingTransport.schedule relocation BoundaryPlan.program.env program.env source_tree_image

theorem release_returns_then_caller :
    ((plan.tree.schedule program.env).filter (fun event ↦ event.time program.env == 1000)).map
      BoundaryPlan.label = ["release", "leave inner", "leave outer", "instruction"] :=
  by decide +kernel

theorem observed : TextResourceAudit.ScheduledMatches certificate 2 1100 := by decide +kernel

def empty_call_tree : MixedSourcePlan.Tree :=
  .sequence (.invoke "empty" 0 0 .empty) (.primitive IdentityProofs.localPulse)

theorem zero_span_keeps_enter_leave_order :
    (empty_call_tree.schedule program.env).map BoundaryPlan.label =
      ["enter empty", "leave empty", "instruction"] := by decide +kernel

#verify_clean source_tree_image
#verify_clean nested_schedule_image
#verify_clean release_returns_then_caller
#verify_clean zero_span_keeps_enter_leave_order
#verify_clean observed
#verify_clean vm_certificate
end Boundary
end FormalRV.Examples.MixedSystemCalls.OrderingProofs
