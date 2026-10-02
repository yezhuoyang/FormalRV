import FormalRV.Examples.GE2021PreparationShared.PreparationServices
import FormalRV.Examples.GE2021PreparationShared.PlacementResources

/-! Scheduling-independent service-work floors for the exact parsed maintenance loop.
Both nested sums reduce by the universal iteration rule. No expanded instruction list is
evaluated. These bounds apply to every machine-admitted permutation/retiming, not just the
concrete schedule whose upper window is proved in PreparationServices. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationBounds
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract
open PreparationProtocol
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def leafWork (axis : Axis) := ProgramResourceBounds.work GE2021Round.Resource.timing
  GE2021Round.Resource.program.env [] axis GE2021Round.LeafInput.leafOps

def batchWork (axis : Axis) := leafWork axis * 3 + PreparationServices.decoderProfile.capacity axis * 12000

theorem round_work (globals : Bindings) (batch round : Nat) (axis : Axis) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] axis (roundOps globals batch round) =
      leafWork axis :=
  PlacementResources.work globals _ _ _ _ (PreparationLoop.borrowed_private_separate batch round) axis

theorem rounds_work (globals : Bindings) (batch count : Nat) (axis : Axis) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] axis (rounds globals batch count) =
      leafWork axis * count :=
  ServiceWorkTransport.iterations (roundOps globals batch) (leafWork axis) count
    (fun i _ ↦ round_work globals batch i axis)

theorem batch_work (globals : Bindings) (batch : Nat) (legal : batch < 9) (axis : Axis) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] axis (batchOps globals batch) =
      batchWork axis := by
  rw [batchOps, ServiceWorkTransport.append, rounds_work]
  have decoderWork : ProgramResourceBounds.work Input.timing (envOf globals) [] axis
      [decoder globals batch] = PreparationServices.decoderProfile.capacity axis * 12000 := by
    simp only [ProgramResourceBounds.work, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, PreparationServices.decoder_weight globals batch legal axis]
    rfl
  rw [decoderWork]
  rfl

theorem work (globals : Bindings) (axis : Axis) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] axis
      (PreparationProtocolSource.operations globals) = batchWork axis * 9 :=
  ServiceWorkTransport.iterations (batchOps globals) (batchWork axis) 9
    (fun i legal ↦ batch_work globals i legal axis)

theorem routing_work (globals : Bindings) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] .routing
      (PreparationProtocolSource.operations globals) = 113724000 := by
  have leaf : leafWork .routing = 4212000 := by
    rw [show leafWork .routing = ProgramResourceBounds.work Input.timing (envOf []) [] .routing
      (PlacementTemplate.ops [] 0 729 0 0) from (PlacementResources.work [] 0 729 0 0 (by decide) .routing).symm]
    exact PlacementResources.routing_work [] 0 729 0 0 (by decide)
  rw [work, batchWork, leaf]
  rfl

/-- Every service capacity remains visible when changing the machine supply. -/
theorem lower (globals : Bindings) (supply : Supply) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions (PreparationProtocolSource.operations globals) candidate)
    (admitted : MachineContract.check Input.timing (envOf globals) supply peak candidate
      (VerifiedResources.factoryDemand []) = true) (axis : Axis) :
    batchWork axis * 9 ≤ capacity supply axis * TextResourceAudit.completionNs Input.timing (envOf globals) candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted axis
  rw [work] at bound
  exact bound

theorem routing_lower (globals : Bindings) (supply : Supply) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions (PreparationProtocolSource.operations globals) candidate)
    (admitted : MachineContract.check Input.timing (envOf globals) supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    113724000 ≤ capacity supply .routing * TextResourceAudit.completionNs Input.timing (envOf globals) candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work] at bound
  exact bound

theorem fixed_routing_lower (globals : Bindings) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions (PreparationProtocolSource.operations globals) candidate)
    (admitted : MachineContract.check Input.timing (envOf globals) Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    9477000 ≤ TextResourceAudit.completionNs Input.timing (envOf globals) candidate := by
  have bound := routing_lower globals Input.supply candidate peak same admitted
  change 113724000 ≤ 12 * _ at bound
  omega

#verify_clean round_work
#verify_clean rounds_work
#verify_clean batch_work
#verify_clean work
#verify_clean routing_work
#verify_clean lower
#verify_clean routing_lower
#verify_clean fixed_routing_lower
end FormalRV.Examples.GE2021PreparationShared.PreparationBounds
