import FormalRV.Examples.GE2021Readout.CallerServicePhases
import FormalRV.Examples.GE2021Readout.CallerMaintenanceSchedule

/-! Compose the two nested maintenance loops from opaque batch contracts. Empty slots retain
their compiler-assigned interval, so subsequent calls are never moved into the skipped slot. -/
namespace FormalRV.Examples.GE2021Readout.CallerMaintenanceServices
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
open MachineContract GadgetServices CallerSource CallerServicePhases
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
set_option Elab.async false

def innerScope := "rv_maint_patch" :: CallerSource.scope

theorem child_scope (globals locals : Bindings) (k : Nat)
    (supplied : ParameterScope.Supplies innerScope (locals ++ globals)) :
    ParameterScope.Supplies MaintenanceExpansion.scope
      ((("rv_maint_data_present", k) :: locals) ++ globals) :=
  SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_maint_data_present" k)
    (by intro name member
        simp only [MaintenanceExpansion.scope, innerScope, CallerSource.scope,
          List.mem_cons, List.mem_singleton] at member ⊢
        tauto)

def presentGroups (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies innerScope (locals ++ globals)) :=
  (List.range (CallerSource.count.eval (envOf (locals ++ globals)))).map (fun k ↦
    CallerServicePhases.maintenance globals (("rv_maint_data_present", k) :: locals)
      (epoch+k*9660600) (child_scope globals locals k supplied))

def slot (epoch : Nat) : Reservation := ⟨epoch+9820440, epoch+19481040, MaintenanceServices.profile⟩

def presentGroup (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies innerScope (locals ++ globals)) : Group :=
  SequentialServiceContract.compose (presentGroups globals locals epoch supplied) (slot epoch)
    (by change epoch+9820440 ≤ epoch+19481040; omega)
    (by
      apply IterationResources.ordered_groups
      intro i j earlier _
      change 1073400*9+(epoch+i*9660600+9820440) ≤ epoch+j*9660600+9820440
      omega)
    (by
      intro item member
      obtain ⟨k, index, rfl⟩ := List.mem_map.mp member
      have bound := CallerMaintenanceSchedule.presence_at_most_one (envOf (locals ++ globals))
      have legal := List.mem_range.mp index
      change epoch+9820440 ≤ epoch+k*9660600+9820440 ∧
        1073400*9+(epoch+k*9660600+9820440) ≤ epoch+19481040
      omega)
    (by
      intro item member axis
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_refl _)

theorem present_exact (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies innerScope (locals ++ globals)) :
    (presentGroup globals locals epoch supplied).ops =
      CallerSource.presentOps globals locals epoch := by
  simp only [presentGroup, SequentialServiceContract.compose, composeWithin, compose,
    presentGroups, List.flatMap_map]
  rfl

def slots (globals locals : Bindings) := CallerSource.upper.eval (envOf (locals ++ globals)) -
  CallerSource.lower.eval (envOf (locals ++ globals))

def groups (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :=
  (List.range (slots globals locals)).map (fun j ↦ presentGroup globals
    (("rv_maint_patch", CallerSource.lower.eval (envOf (locals ++ globals))+j) :: locals)
    (epoch+j*9660600) (ScopeBindings.push supplied "rv_maint_patch" _))

def parent (globals locals : Bindings) (epoch : Nat) : Reservation :=
  ⟨epoch+9820440, epoch+slots globals locals*9660600+9820440, MaintenanceServices.profile⟩

def physical (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) : Group :=
  SequentialServiceContract.compose (groups globals locals epoch supplied)
    (parent globals locals epoch)
    (by change epoch+9820440 ≤ epoch+slots globals locals*9660600+9820440; omega)
    (by
      apply IterationResources.ordered_groups
      intro i j earlier _
      change epoch+i*9660600+19481040 ≤ epoch+j*9660600+9820440
      omega)
    (by
      intro item member
      obtain ⟨j, index, rfl⟩ := List.mem_map.mp member
      have legal := List.mem_range.mp index
      change epoch+9820440 ≤ epoch+j*9660600+9820440 ∧
        epoch+j*9660600+19481040 ≤ epoch+slots globals locals*9660600+9820440
      omega)
    (by
      intro item member axis
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_refl _)

theorem exact_ops (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    (physical globals locals epoch supplied).ops =
      CallerSource.maintenanceOps globals locals epoch := by
  change (groups globals locals epoch supplied).flatMap CertifiedGroup.ops = _
  simp only [groups, List.flatMap_map, Function.comp_def, present_exact]
  rfl

def group (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) : Group :=
  ⟨parent globals locals epoch, CallerSource.maintenanceOps globals locals epoch, by
    rw [← exact_ops globals locals epoch supplied]
    exact (physical globals locals epoch supplied).accepted⟩

theorem timed (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    (CallerSource.maintenanceOps globals locals epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  apply IterationResources.all_trips
  intro j _
  apply IterationResources.all_trips
  intro k _
  exact CallerServicePhases.maintenance_timed _ _ _
    (CallerMaintenanceSchedule.child_scope globals locals _ k supplied)

#verify_clean child_scope
#verify_clean presentGroup
#verify_clean present_exact
#verify_clean physical
#verify_clean exact_ops
#verify_clean group
#verify_clean timed
end FormalRV.Examples.GE2021Readout.CallerMaintenanceServices
