import FormalRV.Examples.GE2021Readout.CallerPrefixInstances

/-! Actual maintenance call frames of the readout witness. The extraction and batch loops
remain opaque; only the small outer control selection and address arithmetic are resolved. -/
namespace FormalRV.Examples.GE2021Readout.CallerMaintenanceGeometry
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false

def locals (i patch : Nat) : Bindings :=
  ("rv_maint_data_present", 0) :: ("rv_maint_patch", patch) :: ReadoutServices.locals i

def callOps (i patch slot : Nat) := MaintenanceExpansion.operations Input.program.witness
  (locals i patch) (ReadoutServices.epoch i + slot*9660600)

def first (i : Nat) := if i = 0 then 1 else 0
def second (i : Nat) := if i = 2 then 1 else 2
def secondSlot (i : Nat) := if i = 1 then 2 else 1
def start (i slot : Nat) := ReadoutServices.epoch i + slot*9660600 + 9820440
def finish (i : Nat) := start i (secondSlot i + 1)
def ancilla (i patch : Nat) := 78679*i + 19656*patch + 19711
def syndrome (i patch : Nat) := 197100 + 137809*i + 19656*patch

theorem supplied (i patch : Nat) : ParameterScope.Supplies MaintenanceExpansion.scope
    (locals i patch ++ Input.program.witness) :=
  CallerMaintenanceSchedule.child_scope Input.program.witness (ReadoutServices.locals i)
    patch 0 (ReadoutLower.root_iteration_scope i)

theorem coordinates (i patch : Nat) :
    MaintenanceNormalization.data (envOf (locals i patch ++ Input.program.witness)) = 729*patch ∧
    MaintenanceNormalization.ancilla (envOf (locals i patch ++ Input.program.witness)) =
      ancilla i patch ∧
    MaintenanceNormalization.syndrome (envOf (locals i patch ++ Input.program.witness)) =
      syndrome i patch := by
  let values := envOf (locals i patch ++ Input.program.witness)
  have keys : values "rv_maint_patch" = patch ∧ values "i" = i ∧
      values "rv_pabase" = 0 ∧ values "dataBlocks" = 3 ∧
      values "rv_synbase" = 59130 ∧ values "bits" = 1 ∧
      values "gSep" = 1 ∧ values "pieceLen" = 1 := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change MaintenanceNormalization.data values = _ ∧
    MaintenanceNormalization.ancilla values = _ ∧
    MaintenanceNormalization.syndrome values = _
  simp only [MaintenanceNormalization.data, MaintenanceNormalization.ancilla,
    MaintenanceNormalization.syndrome, MaintenanceSource.readoutCount,
    keys.1, keys.2.1, keys.2.2.1, keys.2.2.2.1, keys.2.2.2.2.1,
    keys.2.2.2.2.2.1, keys.2.2.2.2.2.2.1, keys.2.2.2.2.2.2.2, ancilla, syndrome]
  omega

theorem normalized (i patch slot : Nat) :
    NormalizedExecution.operations program.env (callOps i patch slot) =
      MaintenanceIterations.operations 9 (729*patch) (ancilla i patch) (syndrome i patch)
        (start i slot) := by
  have actual := MaintenanceNormalization.normalized Input.program.witness (locals i patch)
    (ReadoutServices.epoch i + slot*9660600) (supplied i patch)
  simpa only [(coordinates i patch).1, (coordinates i patch).2.1,
    (coordinates i patch).2.2] using actual

attribute [local irreducible] MaintenanceExpansion.operations

theorem present_at (globals bindings : Bindings) (epoch : Nat) (test : Prop)
    [Decidable test]
    (counted : CallerSource.count.eval (envOf (bindings ++ globals)) =
      if test then 0 else 1) :
    CallerSource.presentOps globals bindings epoch = if test then [] else
      MaintenanceExpansion.operations globals (("rv_maint_data_present", 0) :: bindings)
        epoch := by
  unfold CallerSource.presentOps
  rw [counted]
  by_cases condition : test <;> simp only [condition, ↓reduceIte,
    List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, Nat.zero_mul, Nat.add_zero]

theorem present (i patch slot : Nat) : CallerSource.presentOps Input.program.witness
    (("rv_maint_patch", patch) :: ReadoutServices.locals i)
    (ReadoutServices.epoch i+slot*9660600) =
      if patch = i then [] else callOps i patch slot := by
  apply present_at
  rw [CallerMaintenanceSchedule.presence]
  have active : CallerMaintenanceSchedule.active
      (envOf ((("rv_maint_patch", patch) :: ReadoutServices.locals i) ++
        Input.program.witness)) = i := by
    change 0+0+0%2*(0-0)+i = i
    omega
  rw [active]
  have patch_value : envOf ((("rv_maint_patch", patch) :: ReadoutServices.locals i) ++
      Input.program.witness) "rv_maint_patch" = patch := rfl
  rw [patch_value]

attribute [local irreducible] CallerSource.presentOps callOps

theorem source_pair (i : Nat) (legal : i < 3) :
    CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i) =
      callOps i (first i) 0 ++ callOps i (second i) (secondSlot i) := by
  interval_cases i
  · change (List.range 2).flatMap (fun j ↦ CallerSource.presentOps Input.program.witness
      (("rv_maint_patch", 1+j) :: ReadoutServices.locals 0)
      (ReadoutServices.epoch 0+j*9660600)) = _
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present]
    norm_num [first, second, secondSlot]
  · change (List.range 3).flatMap (fun j ↦ CallerSource.presentOps Input.program.witness
      (("rv_maint_patch", 0+j) :: ReadoutServices.locals 1)
      (ReadoutServices.epoch 1+j*9660600)) = _
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present, present]
    simp only [↓reduceIte, List.nil_append]
    norm_num [first, second, secondSlot]
  · change (List.range 2).flatMap (fun j ↦ CallerSource.presentOps Input.program.witness
      (("rv_maint_patch", 0+j) :: ReadoutServices.locals 2)
      (ReadoutServices.epoch 2+j*9660600)) = _
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [present, present]
    norm_num [first, second, secondSlot]

theorem order (i : Nat) (legal : i < 3) :
    first i < 3 ∧ second i < 3 ∧ first i < second i ∧
      start i 0 + 9660600 ≤ start i (secondSlot i) ∧
      start i (secondSlot i) + 9660600 = finish i := by
  interval_cases i <;> decide +kernel

#verify_clean supplied
#verify_clean coordinates
#verify_clean normalized
#verify_clean present_at
#verify_clean present
#verify_clean source_pair
#verify_clean order
end FormalRV.Examples.GE2021Readout.CallerMaintenanceGeometry
