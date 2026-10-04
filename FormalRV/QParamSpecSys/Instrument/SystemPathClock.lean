import FormalRV.QParamSpecSys.Instrument.SystemExecutionPaths
import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanClock

/-! Uniform clock translation of actual scoped event languages and potential inventories.
Guards, numeric loops and recursive calls retain their lexical environments and call fuel.
The language equality covers all paths without enumerating Boolean branch assignments.
-/
namespace FormalRV.QParamSpecSys.SystemPathClock

open FormalRV.System.SysProg SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
open SystemPotentialSSA Materialize
set_option autoImplicit false

def event (delta : Nat) (source : Event) : Event :=
  ⟨source.environment, source.offset + delta, source.instruction⟩

def image (delta : Nat) (allowed : Language) : Language := fun trace ↦
  ∃ source, allowed source ∧ trace = source.map (event delta)

theorem image_empty (delta : Nat) : image delta empty = empty := by
  funext trace
  apply propext
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨[], rfl, rfl⟩

theorem image_append (delta : Nat) (left right : Language) :
    image delta (append left right) = append (image delta left) (image delta right) := by
  funext trace
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, List.map_append⟩
  · rintro ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a ++ b, ⟨a, b, ha, hb, rfl⟩, List.map_append.symm⟩

theorem image_trips (delta : Nat) (allowed : Nat → Language) (indices : List Nat) :
    image delta (trips allowed indices) = trips (fun i ↦ image delta (allowed i)) indices := by
  induction indices with
  | nil => exact image_empty delta
  | cons i rest ih =>
      simpa only [trips, ih] using image_append delta (allowed i) (trips allowed rest)

theorem paths_shift (delta : Nat) (before after : CallLanguages)
    (calls : ∀ name args start,
      after name args (start + delta) = image delta (before name args start))
    (env : Environment) (offset : Nat) (program : SysProg) :
    paths after env (offset + delta) program = image delta (paths before env offset program) := by
  induction program generalizing env offset with
  | skip => exact (image_empty delta).symm
  | op op =>
      funext trace
      apply propext
      constructor
      · rintro rfl; exact ⟨_, rfl, rfl⟩
      · rintro ⟨_, rfl, rfl⟩; rfl
  | seq a b ia ib => simp only [paths, ia, ib, image_append]
  | guard bands body ih =>
      funext trace
      simp only [paths, ih, image]
      apply propext
      constructor
      · rintro (rfl | ⟨source, allowed, rfl⟩)
        · exact ⟨[], Or.inl rfl, rfl⟩
        · exact ⟨source, Or.inr allowed, rfl⟩
      · rintro ⟨source, (rfl | allowed), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨source, allowed, rfl⟩
  | forRange name lo hi period body ih =>
      simp only [paths, image_trips]
      congr 1
      funext j
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (bind env name (lo.eval env + j)) (offset + j * period.toNs env)
  | call name args time =>
      simpa only [paths, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        calls name (args.map (fun arg ↦ arg.eval env)) (offset + time.toNs env)

theorem language_shift (delta : Nat) (gadgets : List SysGadget) (globals : Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg) :
    SystemExecutionPaths.language gadgets globals fuel env (offset + delta) program =
      image delta (SystemExecutionPaths.language gadgets globals fuel env offset program) := by
  induction fuel generalizing env offset program with
  | zero =>
      apply paths_shift
      intro name args start
      funext trace
      simp [image]
  | succ fuel ih =>
      apply paths_shift
      intro name args start
      cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
      | none => funext trace; simp [image]
      | some gadget =>
          by_cases arity : args.length = gadget.formals.length
          · simp only [if_pos arity]
            exact ih _ _ _
          · funext trace; simp [arity, image]

theorem inventory_shift (delta : Nat) (before after : CallInventory)
    (calls : ∀ name args start,
      after name args (start + delta) = (before name args start).map (event delta))
    (env : Environment) (offset : Nat) (program : SysProg) :
    inventory after env (offset + delta) program =
      (inventory before env offset program).map (event delta) := by
  induction program generalizing env offset with
  | skip | op => rfl
  | seq a b ia ib => simp only [inventory, ia, ib, List.map_append]
  | guard bands body ih => exact ih env offset
  | forRange name lo hi period body ih =>
      simp only [inventory, List.map_flatMap]
      congr 1
      funext j
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (bind env name (lo.eval env + j)) (offset + j * period.toNs env)
  | call name args time =>
      simpa only [inventory, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        calls name (args.map (fun arg ↦ arg.eval env)) (offset + time.toNs env)

theorem execution_inventory_shift (delta : Nat) (gadgets : List SysGadget) (globals : Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg) :
    executionInventory gadgets globals fuel env (offset + delta) program =
      (executionInventory gadgets globals fuel env offset program).map (event delta) := by
  induction fuel generalizing env offset program with
  | zero => exact inventory_shift delta _ _ (fun _ _ _ ↦ rfl) env offset program
  | succ fuel ih =>
      apply inventory_shift
      intro name args start
      cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
      | none => rfl
      | some gadget =>
          by_cases arity : args.length = gadget.formals.length
          · simp only [if_pos arity]
            exact ih _ _ _
          · simp [arity]

theorem reifies_shift {events : List Event} {ops : List SysOp} (proof : Reifies events ops)
    (env : Environment) (delta : Nat) :
    Reifies (events.map (event delta)) (ops.map (ClockTranslation.operation env delta)) := by
  induction proof with
  | nil => exact .nil
  | cons closed rest ih =>
      simpa only [List.map_cons, event, MixedPlanClock.instantiate] using
        Reifies.cons (offset := _ + delta) closed ih

#verify_clean paths_shift
#verify_clean language_shift
#verify_clean inventory_shift
#verify_clean execution_inventory_shift
#verify_clean reifies_shift

end FormalRV.QParamSpecSys.SystemPathClock
