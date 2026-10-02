import FormalRV.Examples.GE2021Readout.ExtractionOwnership

/-! Whole-call exclusion through the caller's optional and patch-count loops. Empty slots
keep their original time positions; no caller may borrow an extraction's idle qubits. -/
namespace FormalRV.Examples.GE2021Readout.CallerOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open ExtractionOwnership
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

def present (globals locals : Bindings) (epoch : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies CallerMaintenanceServices.innerScope (locals ++ globals)) :
    Box globals locals stack epoch CallerSource.present (epoch+9820440) (epoch+19481040) := by
  rw [CallerSource.present_shape]
  apply BoundedOwnership.loop 0 (CallerSource.count.eval (envOf (locals ++ globals)))
    9660600 _ _ (fun k ↦ epoch+k*9660600+9820440)
    (fun k ↦ epoch+k*9660600+19481040) rfl (by simp only [nexpr_eval, Nat.sub_zero]) rfl
  · intro k _
    simp only [Nat.zero_add]
    exact ExtractionOwnership.maintenance globals (("rv_maint_data_present", k) :: locals)
      (epoch+k*9660600) stack fresh (CallerMaintenanceServices.child_scope globals locals k supplied)
  · intro i j earlier _; omega
  · intro k legal
    have atMost := CallerMaintenanceSchedule.presence_at_most_one (envOf (locals ++ globals))
    constructor <;> omega

def maintenance (globals locals : Bindings) (epoch : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    Box globals locals stack epoch CallerSource.maintenance (epoch+9820440)
      (epoch+CallerMaintenanceServices.slots globals locals*9660600+9820440) := by
  rw [CallerSource.maintenance_shape]
  apply BoundedOwnership.loop (CallerSource.lower.eval (envOf (locals ++ globals)))
    (CallerMaintenanceServices.slots globals locals) 9660600 _ _
    (fun j ↦ epoch+j*9660600+9820440) (fun j ↦ epoch+j*9660600+19481040) rfl rfl rfl
  · intro j _
    exact present globals
      (("rv_maint_patch", CallerSource.lower.eval (envOf (locals ++ globals))+j) :: locals)
      (epoch+j*9660600) stack fresh (ScopeBindings.push supplied "rv_maint_patch" _)
  · intro i j earlier _; omega
  · intro j legal; constructor <;> omega

#verify_clean present
#verify_clean maintenance
end FormalRV.Examples.GE2021Readout.CallerOwnership
