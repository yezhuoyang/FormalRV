import FormalRV.Examples.GE2021Readout.CallerSource
import FormalRV.Examples.GE2021Readout.MaintenanceTiming
import FormalRV.Examples.GE2021Readout.MaintenanceLower

/-! Resource arithmetic of the enclosing maintenance loops. Work counts only executed
calls; completion follows the emitted slot numbers, including empty slots. No local
extraction implementation is evaluated, even for a large number of resident patches. -/
namespace FormalRV.Examples.GE2021Readout.CallerMaintenanceSchedule
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
open CallerSource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def active (values : String → Nat) := values "rv_database" + values "pBase" +
  values "numMults" % 2 * (values "wBase" - values "pBase") + values "i"

theorem presence (values : String → Nat) :
    count.eval values = if values "rv_maint_patch" = active values then 0 else 1 := by
  change 1 - (1 - (values "rv_maint_patch"*729 - active values*729 +
    (active values*729 - values "rv_maint_patch"*729))) = _
  split <;> omega

theorem presence_at_most_one (values : String → Nat) : count.eval values ≤ 1 := by
  rw [presence]
  split <;> omega

theorem lower_endpoint (values : String → Nat) (positive : 0 < values "dataBlocks") :
    lower.eval values = if active values = 0 then 1 else 0 := by
  change (1 - (1 - values "dataBlocks")) * (1 - (1 - (1 - active values*729))) = _
  have factor : 1 - (1 - values "dataBlocks") = 1 := by omega
  rw [factor, Nat.one_mul]
  split <;> omega

theorem upper_endpoint (values : String → Nat) (legal : active values < values "dataBlocks") :
    upper.eval values = values "dataBlocks" -
      (if active values + 1 = values "dataBlocks" then 1 else 0) := by
  change values "dataBlocks" - (1 - (1 - values "dataBlocks")) *
    (1 - (1 - (1 - ((values "dataBlocks"-1)*729 - active values*729 +
      (active values*729 - (values "dataBlocks"-1)*729))))) = _
  have factor : 1 - (1 - values "dataBlocks") = 1 := by omega
  rw [factor, Nat.one_mul]
  split <;> omega

theorem child_scope (globals locals : Bindings) (patch present : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    ParameterScope.Supplies MaintenanceExpansion.scope
      ((("rv_maint_data_present", present) :: ("rv_maint_patch", patch) :: locals) ++ globals) :=
  SourceLoopFamily.restrict
    (ScopeBindings.push (ScopeBindings.push supplied "rv_maint_patch" patch)
      "rv_maint_data_present" present)
    (by intro name member
        simp only [MaintenanceExpansion.scope, scope, List.mem_cons, List.mem_singleton]
          at member ⊢
        tauto)

theorem completion (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    TextResourceAudit.completionNs Input.timing Resource.program.env
      (maintenanceOps globals locals epoch) ≤ epoch +
        (upper.eval (envOf (locals ++ globals)) - lower.eval (envOf (locals ++ globals))) *
          9660600 + 9820440 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, opMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨j, slot, presentMember⟩ := List.mem_flatMap.mp opMember
  obtain ⟨k, entered, inside⟩ := List.mem_flatMap.mp presentMember
  have atMost := presence_at_most_one
    (envOf ((("rv_maint_patch", lower.eval (envOf (locals ++ globals))+j) :: locals) ++ globals))
  have valid := List.mem_range.mp entered
  have zero : k = 0 := by omega
  subst k
  have saved := MaintenanceTiming.source globals
    (("rv_maint_data_present", 0) ::
      ("rv_maint_patch", lower.eval (envOf (locals ++ globals))+j) :: locals)
    (epoch+j*9660600+0*9660600) (child_scope globals locals _ 0 supplied)
  have finish := (TextResourceAudit.completion_le_iff _ _ _ _).mp saved _
    (List.mem_map.mpr ⟨op, inside, rfl⟩)
  have earlier := List.mem_range.mp slot
  exact finish.trans (by omega)

def executedCalls (globals locals : Bindings) :=
  let values := envOf (locals ++ globals)
  ((List.range (upper.eval values - lower.eval values)).map (fun j ↦
    count.eval (envOf ((("rv_maint_patch", lower.eval values+j) :: locals) ++ globals)))).sum

theorem present_work (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies ("rv_maint_patch" :: scope) (locals ++ globals)) :
    ProgramResourceBounds.work Input.timing Resource.program.env [] .routing
      (presentOps globals locals epoch) = 113724000 * count.eval (envOf (locals ++ globals)) := by
  apply ServiceWorkTransport.iterations
  intro j _
  exact MaintenanceLower.source_work globals _ _
    (SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_maint_data_present" j)
      (by intro name member
          simp only [MaintenanceExpansion.scope, scope, List.mem_cons, List.mem_singleton]
            at member ⊢
          tauto))

theorem routing_work (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    ProgramResourceBounds.work Input.timing Resource.program.env [] .routing
      (maintenanceOps globals locals epoch) = 113724000 * executedCalls globals locals := by
  let values := envOf (locals ++ globals)
  have fold (indices : List Nat) :
      ProgramResourceBounds.work Input.timing Resource.program.env [] .routing
        (indices.flatMap (fun j ↦ presentOps globals
          (("rv_maint_patch", lower.eval values+j) :: locals) (epoch+j*9660600))) =
      113724000 * (indices.map (fun j ↦ count.eval
        (envOf ((("rv_maint_patch", lower.eval values+j) :: locals) ++ globals)))).sum := by
    induction indices with
    | nil => rfl
    | cons j rest ih =>
      rw [List.flatMap_cons, ServiceWorkTransport.append,
        present_work globals _ _ (ScopeBindings.push supplied _ _), ih,
        List.map_cons, List.sum_cons, Nat.mul_add]
  exact fold _

#verify_clean presence
#verify_clean presence_at_most_one
#verify_clean lower_endpoint
#verify_clean upper_endpoint
#verify_clean child_scope
#verify_clean completion
#verify_clean present_work
#verify_clean routing_work
end FormalRV.Examples.GE2021Readout.CallerMaintenanceSchedule
