import FormalRV.Examples.MixedSystemCalls.Proofs
import FormalRV.QParamSpecSys.Composition.ClockTranslation
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.CallMemory.IdentityFrames
import FormalRV.QParamSpecSys.CallMemory.ActionTransport

/-! Relocate the actual mixed loop/call/factory workload. The old execution proof is reused;
the target text also receives independent complete VM admission as an audit of the binding.
-/
namespace FormalRV.Examples.MixedSystemCalls.IdentityProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def swap01 (index : Nat) : Nat := if index = 0 then 1 else if index = 1 then 0 else index

theorem swap01_injective : Function.Injective swap01 := by
  intro a b equal
  unfold swap01 at equal
  split_ifs at equal <;> omega

def relocation : IdentityTransport.Renaming :=
  .ofIndices
    (fun reg index ↦ match reg with | .data => swap01 index | .anc => index + 100 | _ => index)
    (fun reg index ↦ index + if reg = .syndrome then 200 else 20)
    (by intro reg; cases reg <;> simp [Function.Injective, swap01_injective.eq_iff])
    (by intro reg a b equal; exact Nat.add_right_cancel equal)

def shiftIndices (delta : Nat) : IdentityTransport.Renaming :=
  .ofIndices (fun _ index ↦ index + delta) (fun _ index ↦ index + delta)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)

def localPulse : SysOp :=
  {kind := .gate1q 0, qubits := [Site.dataAt (.var "q")], startAt := ⟨.lit 0, .ns⟩}

/-- A changed address parameter uses the same gadget instruction at every natural base/offset. -/
theorem scalar_parameter_image (base delta : Nat) :
    IdentityTransport.OpImage (shiftIndices delta)
      (Materialize.envOf [("q", base)]) (Materialize.envOf [("q", base + delta)])
      localPulse localPulse := by
  constructor <;>
    simp [localPulse, shiftIndices, IdentityTransport.Renaming.ofIndices,
      Materialize.kindExprs, Materialize.envOf, Lifetimes.keysOf, Lifetimes.siteKeys,
      Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.shapeOK, Lifetimes.validSites, Lifetimes.unique, siteKeysAt,
      Site.dataAt, Protocol.recordKeys, Protocol.bandsValid, Time.toNs,
      nexpr_eval]

namespace Relocated
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_renamed.sysprog"
end Relocated

theorem actual_instruction_images :
    List.Forall₂ (IdentityTransport.OpImage relocation mixed_two.program.env Relocated.program.env)
      mixed_two.ops Relocated.ops := by decide +kernel

def original := ClockTranslation.ofVerified mixed_two.certificate.execution.region

def transported := IdentityTransport.execution relocation actual_instruction_images original

theorem transported_qubits : transported.memoryAfter.peak ≤ 6 := transported.peakBound

theorem physical_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight Relocated.timing Relocated.program.env axis
      (extra := VerifiedResources.factoryDemand Relocated.factories))
      (MachineContract.traceWindows Relocated.timing Relocated.program.env Relocated.ops) time ≤
      MachineContract.capacity Relocated.supply axis := by
  have equal := IdentityTransport.service_load relocation mixed_two.timing mixed_two.factories
    actual_instruction_images axis time
  change Laws.loadAt (MachineContract.weight mixed_two.timing Relocated.program.env axis
      (extra := VerifiedResources.factoryDemand mixed_two.factories))
      (MachineContract.traceWindows mixed_two.timing Relocated.program.env Relocated.ops) time ≤
      MachineContract.capacity mixed_two.supply axis
  rw [equal]
  exact (mixed_two.every_service_fits axis time).2

theorem actual_event_images :
    List.Forall₂
      (IdentityTransport.EventImage relocation mixed_two.program.env Relocated.program.env)
      (CallMemory.events mixed_two.program.env mixed_two.source_services.block.actions)
      (CallMemory.events Relocated.program.env Relocated.source_services.block.actions) :=
  by
    apply IdentityTransport.events_images
    decide +kernel

theorem opaque_execution :
    CallMemory.run mixed_two.timing Relocated.program.env
      (CallMemory.events Relocated.program.env Relocated.source_services.block.actions)
      (IdentityTransport.frameState relocation
        (CallMemory.initial (VerifiedResources.dataInputs 2))) =
    some (IdentityTransport.frameState relocation mixed_two.source_services.memory.final) := by
  have ran : CallMemory.run mixed_two.timing mixed_two.program.env
      (CallMemory.events mixed_two.program.env mixed_two.source_services.block.actions)
      (CallMemory.initial (VerifiedResources.dataInputs 2)) =
      some mixed_two.source_services.memory.final := mixed_two.source_services.memory.executed
  rw [IdentityTransport.frame_run relocation mixed_two.timing actual_event_images, ran]
  rfl

theorem opaque_peak :
    (IdentityTransport.frameState relocation mixed_two.source_services.memory.final).peak ≤ 6 :=
  mixed_two.source_services.memoryBudget

theorem hand_observation : TextResourceAudit.ScheduledMatches Relocated.certificate 6 23800 :=
  by decide +kernel

/-- Relocated identities retain the factory-work lower bound for every admissible retiming. -/
theorem every_schedule_time_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate Relocated.timing Relocated.program.env
      Relocated.supply Relocated.factories (Relocated.totals.data.eval Relocated.program.env) body)
    (same : ProgramResourceBounds.SameInstructions Relocated.raw candidate.ops) :
    10000 ≤ TextResourceAudit.completionNs
      Relocated.timing Relocated.program.env candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff Relocated.timing Relocated.program.env
    candidate.ops _).mp (Nat.le_refl _)
  have bound := ProgramResourceBounds.every_schedule_work_floor
    Relocated.raw candidate same .factories _ ends
  have amount : ProgramResourceBounds.work Relocated.timing Relocated.program.env
      Relocated.factories .factories Relocated.raw = 10000 := by decide +kernel
  rw [amount] at bound
  change 10000 ≤ 1 * TextResourceAudit.completionNs
    Relocated.timing Relocated.program.env candidate.ops at bound
  simpa only [Nat.one_mul] using bound

#verify_clean swap01_injective
#verify_clean scalar_parameter_image
#verify_clean actual_instruction_images
#verify_clean transported
#verify_clean transported_qubits
#verify_clean physical_services
#verify_clean actual_event_images
#verify_clean opaque_execution
#verify_clean opaque_peak
#verify_clean hand_observation
#verify_clean every_schedule_time_lower
#verify_clean Relocated.vm_certificate
end FormalRV.Examples.MixedSystemCalls.IdentityProofs
