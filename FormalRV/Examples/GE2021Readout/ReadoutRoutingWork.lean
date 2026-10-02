import FormalRV.Examples.GE2021Readout.ReadoutServices

/-! Exact mandatory routing work of the full readout. Surgery contributes in addition to
active/idle extraction. The floor is independent of emitted timestamps and instruction order. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutRoutingWork
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

theorem preparation (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies PreparationSource.scope (locals ++ globals)) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (PreparationSource.operations globals locals epoch) = 0 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing program.env [] .routing
    (NormalizedExecution.operations program.env
      (PreparationSource.operations globals locals epoch)) = 0
  rw [CallerPreparation.normalized globals locals epoch supplied, CallerPreparation.physical,
    ServiceWorkTransport.shift, ServiceWorkTransport.image (RegisterOffset.images _ _ _ _)]
  decide +kernel

theorem surgery (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (SurgeryExpansion.operations globals locals epoch) = 972000 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing program.env [] .routing
    (NormalizedExecution.operations program.env
      (SurgeryExpansion.operations globals locals epoch)) = 972000
  rw [CallerSurgery.normalized globals locals epoch supplied, CallerSurgery.physical,
    ServiceWorkTransport.shift, ServiceWorkTransport.image (RegisterOffset.images _ _ _ _)]
  exact SurgeryResources.routing_work 27

theorem tail (i : Nat) (legal : i < 3) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
        (ReadoutServices.epoch i)) = 0 := by
  interval_cases i <;> decide +kernel

theorem iteration (i : Nat) (legal : i < 3) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (ReadoutAssembly.iterationOps Input.program.witness (ReadoutServices.locals i)
        (ReadoutServices.epoch i)) = 342144000 := by
  have others : CallerMaintenanceSchedule.executedCalls Input.program.witness
      (ReadoutServices.locals i) = 2 := ReadoutLower.root_other_patches i legal
  rw [ReadoutAssembly.iterationOps, ServiceWorkTransport.append, ServiceWorkTransport.append,
    ServiceWorkTransport.append, ServiceWorkTransport.append,
    preparation _ _ _ (ReadoutServices.preparation_scope i),
    surgery Input.program.witness (ReadoutServices.locals i) (ReadoutServices.epoch i)
      (ReadoutLower.root_iteration_scope i), ReadoutLower.active_work,
    CallerMaintenanceSchedule.routing_work Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i) (ReadoutLower.root_iteration_scope i), others, tail i legal]

theorem root_work : ProgramResourceBounds.work Input.timing program.env [] .routing
    ReadoutAssembly.rootOps = 1026432000 := by
  unfold ReadoutAssembly.rootOps ReadoutAssembly.operations
  dsimp only
  rw [ReadoutAssembly.root_coordinates.2.1, ReadoutAssembly.root_coordinates.2.2]
  simp only [Nat.zero_add]
  apply ServiceWorkTransport.iterations (amount := 342144000)
  intro i legal
  exact iteration i legal

theorem every_schedule (machine : MachineContract.Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    1026432000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rwa [root_work] at bound

theorem fixed_floor (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    85536000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := every_schedule Input.supply peak candidate same accepted
  change 1026432000 ≤ 12 * _ at bound
  omega

theorem doubled_floor (machine : MachineContract.Supply)
    (routing : machine.routedQubitsPerUs = 24) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    42768000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := every_schedule machine peak candidate same accepted
  rw [routing] at bound
  omega

#verify_clean preparation
#verify_clean surgery
#verify_clean tail
#verify_clean iteration
#verify_clean root_work
#verify_clean every_schedule
#verify_clean fixed_floor
#verify_clean doubled_floor
end FormalRV.Examples.GE2021Readout.ReadoutRoutingWork
