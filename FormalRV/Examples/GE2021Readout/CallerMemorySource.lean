import FormalRV.Examples.GE2021Readout.CallerMemoryExecution
import FormalRV.QParamSpecSys.SourceAssembly.SourceOptionalProjection

/-! Bind the composed phase rules to the original readout syntax. Optional maintenance slots
retain their original clocks, including the unused middle slot of the second iteration. -/
namespace FormalRV.Examples.GE2021Readout.CallerMemorySource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open CallerMemoryPhases CallerMaintenanceGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem present (i patch slot : Nat) : project (("rv_maint_patch", patch) :: ReadoutServices.locals i)
    (ReadoutServices.epoch i+slot*9660600) CallerSource.present =
      if patch = i then [] else maintenance i patch slot := by
  have count : CallerSource.count.eval
      (envOf ((("rv_maint_patch", patch) :: ReadoutServices.locals i) ++ Input.program.witness)) =
        if patch = i then 0 else 1 := by
    rw [CallerMaintenanceSchedule.presence]
    have active : CallerMaintenanceSchedule.active
        (envOf ((("rv_maint_patch", patch) :: ReadoutServices.locals i) ++ Input.program.witness)) = i := by
      change 0+0+0%2*(0-0)+i = i
      omega
    rw [active]
    rfl
  change SourceActionProjection.actions _ _ _ _ CallerSource.present = _
  rw [CallerSource.present_shape]
  exact SourceOptionalProjection.zero_or_one Input.program.witness
    (("rv_maint_patch", patch) :: ReadoutServices.locals i)
    (ReadoutMemoryPlan.calls Input.program.witness) (ReadoutServices.epoch i+slot*9660600)
    "rv_maint_data_present" CallerSource.count ⟨.lit 9660600, .ns⟩ MaintenanceSource.loop
    (patch = i) count
theorem maintenance_pair (i : Nat) (legal : i < 3) : project (ReadoutServices.locals i)
    (ReadoutServices.epoch i) CallerSource.maintenance =
      maintenance i (first i) 0 ++ maintenance i (second i) (secondSlot i) := by
  interval_cases i
  · change (List.range 2).flatMap (fun j ↦ project
      (("rv_maint_patch", 1+j) :: ReadoutServices.locals 0)
      (ReadoutServices.epoch 0+j*9660600) CallerSource.present) = _
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present]
    norm_num [first, second, secondSlot]
  · change (List.range 3).flatMap (fun j ↦ project
      (("rv_maint_patch", 0+j) :: ReadoutServices.locals 1)
      (ReadoutServices.epoch 1+j*9660600) CallerSource.present) = _
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present, present]
    simp only [↓reduceIte, List.nil_append]
    norm_num [first, second, secondSlot]
  · change (List.range 2).flatMap (fun j ↦ project
      (("rv_maint_patch", 0+j) :: ReadoutServices.locals 2)
      (ReadoutServices.epoch 2+j*9660600) CallerSource.present) = _
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present]
    norm_num [first, second, secondSlot]

theorem actions_five (i : Nat) : CallerMemoryExecution.actions i = preparation i ++
    (active i ++ (maintenance i (first i) 0 ++
      (maintenance i (second i) (secondSlot i) ++ finalization i))) := by
  simp only [CallerMemoryExecution.actions, CallMemoryIterations.actions, List.range_succ,
    List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, CallerMemoryExecution.phase, List.append_assoc]

theorem iteration (i : Nat) (legal : i < 3) : project (ReadoutServices.locals i)
    (ReadoutServices.epoch i) PreparationSource.iteration = CallerMemoryExecution.actions i := by
  rw [actions_five]
  let p := project (ReadoutServices.locals i) (ReadoutServices.epoch i)
  have source := CallerSource.iteration_shape
  change p PreparationSource.iteration = _
  rw [source]
  change p PreparationSource.allocation ++ (p PreparationSource.plus ++
    (p PreparationSource.batches ++ (p SurgerySource.loop ++ (active i ++
      (p CallerSource.maintenance ++ finalization i))))) = _
  have pair : p CallerSource.maintenance =
      maintenance i (first i) 0 ++ maintenance i (second i) (secondSlot i) := maintenance_pair i legal
  rw [pair]
  change _ = ((p PreparationSource.allocation ++
    (p PreparationSource.plus ++ p PreparationSource.batches)) ++ p SurgerySource.loop) ++ _
  simp only [List.append_assoc]

theorem root : ReadoutSourceLayout.root.actions =
    CallMemoryIterations.actions CallerMemoryExecution.actions 3 := by
  rw [ReadoutMemoryPlan.root_exact]
  change (List.range 3).flatMap (fun i ↦ project (("i", 0+i) :: ReadoutAssembly.locals)
    (0+i*38929315) PreparationSource.iteration) = _
  simp only [Nat.zero_add]
  apply List.flatMap_congr
  intro i member
  exact iteration i (List.mem_range.mp member)

#verify_clean present
#verify_clean maintenance_pair
#verify_clean actions_five
#verify_clean iteration
#verify_clean root
end FormalRV.Examples.GE2021Readout.CallerMemorySource
