import FormalRV.Examples.GE2021Readout.ReadoutAssembly
import FormalRV.Examples.GE2021Readout.CallerMaintenanceSchedule

/-! A lower bound for the complete readout source and every admitted retiming/reordering.
It counts the mandatory active and idle extraction traffic at the actual caller bindings.
Preparation, surgery and cleanup add nonnegative work; dropping them weakens the bound.
This does not assert that the upper schedule's lifetime/protocol certificate is finished. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutLower
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

theorem active_work (globals locals : Bindings) (epoch : Nat) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (ActiveExtractionSource.operations globals locals epoch) = 113724000 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing program.env [] .routing
    (NormalizedExecution.operations program.env
      (ActiveExtractionSource.operations globals locals epoch)) = _
  rw [ActiveExtractionSource.normalized, ExtractionFrame.operations, ServiceWorkTransport.shift,
    ExtractionFrame.relocated, ServiceWorkTransport.image (RegisterOffset.images program.env
      (LeafTemplate.qDelta _ _) (LeafTemplate.cDelta _) _)]
  have saved : ProgramResourceBounds.work Input.timing program.env [] .routing
      (Repetition.operations 27) = 4212000*27 := by
    apply ServiceWorkTransport.iterations
    intro i _
    rw [ServiceWorkTransport.shift, Repetition.body, ServiceWorkTransport.image
      (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i) _)]
    exact RepetitionResource.local_routing_work
  exact saved

theorem iteration_work (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    113724000 * (1 + CallerMaintenanceSchedule.executedCalls globals locals) ≤
      ProgramResourceBounds.work Input.timing program.env [] .routing
        (ReadoutAssembly.iterationOps globals locals epoch) := by
  rw [ReadoutAssembly.iterationOps, ServiceWorkTransport.append, ServiceWorkTransport.append,
    ServiceWorkTransport.append, ServiceWorkTransport.append, active_work,
    CallerMaintenanceSchedule.routing_work globals locals epoch supplied]
  omega

theorem root_iteration_scope (i : Nat) : ParameterScope.Supplies CallerSource.scope
    ((("i", i) :: ReadoutAssembly.locals) ++ Input.program.witness) :=
  SourceLoopFamily.restrict (ScopeBindings.push ReadoutAssembly.root_scope "i" i)
    (by intro name member
        simp only [CallerSource.scope, ReadoutAssembly.scope_names,
          List.mem_cons, List.mem_singleton] at member ⊢
        tauto)

theorem root_other_patches (i : Nat) (legal : i < 3) :
    CallerMaintenanceSchedule.executedCalls Input.program.witness
      (("i", i) :: ReadoutAssembly.locals) = 2 := by
  interval_cases i <;> decide +kernel

/-- Induction on repetition count, using one local inequality per body family. -/
theorem work_iterations (body : Nat → List SysOp) (amount n : Nat)
    (localWork : ∀ i < n, amount ≤
      ProgramResourceBounds.work Input.timing program.env [] .routing (body i)) :
    amount*n ≤ ProgramResourceBounds.work Input.timing program.env [] .routing
      ((List.range n).flatMap body) := by
  induction n with
  | zero => simp [ProgramResourceBounds.work]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ServiceWorkTransport.append, Nat.mul_succ]
    exact Nat.add_le_add (ih (fun i h ↦ localWork i (Nat.lt_succ_of_lt h)))
      (localWork n (Nat.lt_succ_self n))

theorem root_work : 1023516000 ≤ ProgramResourceBounds.work Input.timing program.env [] .routing
    ReadoutAssembly.rootOps := by
  unfold ReadoutAssembly.rootOps ReadoutAssembly.operations
  dsimp only
  rw [ReadoutAssembly.root_coordinates.2.1]
  apply work_iterations (amount := 341172000) (n := 3)
  intro i legal
  have bound := iteration_work Input.program.witness (("i", i) :: ReadoutAssembly.locals)
    (0+i*ReadoutAssembly.period.toNs
      (envOf (ReadoutAssembly.locals ++ Input.program.witness))) (root_iteration_scope i)
  rw [root_other_patches i legal] at bound
  exact bound

/-- A necessary condition on every schedule of the complete source, on any machine supply. -/
theorem every_schedule (machine : MachineContract.Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    1023516000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing program.env candidate :=
  root_work.trans (ServiceWorkReuse.every_machine_schedule same accepted .routing)

theorem fixed_routing_lower (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    85293000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := every_schedule Input.supply peak candidate same accepted
  change 1023516000 ≤ 12 * _ at bound
  omega

#verify_clean active_work
#verify_clean iteration_work
#verify_clean root_iteration_scope
#verify_clean root_other_patches
#verify_clean work_iterations
#verify_clean root_work
#verify_clean every_schedule
#verify_clean fixed_routing_lower
end FormalRV.Examples.GE2021Readout.ReadoutLower
