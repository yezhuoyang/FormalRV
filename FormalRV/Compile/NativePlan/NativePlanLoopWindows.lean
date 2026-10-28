import FormalRV.Compile.NativePlan.NativePlanWindows
import FormalRV.Compile.Lowering.Loops.LoopBodySlots

/-!
# Loop pitches composed with the allocation windows

This module composes the native symbolic pitches with all four allocation windows: `advance` and `schedule`
place the trips, and `scheduled`, `pitch_room` and `windows` prove the composition. The local windows are the
induction hypothesis for a loop body, discharged for primitives by `NativePlanWindows`. No parameter sampling
is involved, and arbitrary table environments are retained.
-/

namespace FormalRV.Compile.NativePlanLoopWindows
open NativeLoweringPlan NativePlanReservations NativePlanWindows TranslationValidation
open ReservationTraversal (Bases Ordered Window Windows)
open FormalRV.QEC.Parametric (IdxExpr)

theorem scheduled (base pitch trips : Nat) (bands : Nat → List TargetExecution.Pair)
    (localValid : ∀ i < trips, Window 0 pitch (bands i)) :
    Window base (base + trips * pitch) (ResourceComposition.schedule base pitch trips bands) := by
  have checked := ResourceComposition.schedule_check base pitch trips bands
    (fun i hi ↦ (localValid i hi).checked le_rfl)
  have valid := DynamicFileScope.checkBands_sound checked
  refine ⟨fun b hb ↦ ⟨?_, valid.1 b hb⟩, valid.2⟩
  obtain ⟨i, _, member⟩ := List.mem_flatMap.mp hb
  obtain ⟨span, _, rfl⟩ := List.mem_map.mp member
  dsimp [ResourcePitch.band]
  omega

def advance (base pitch : Bases) (trips : Nat) : Bases :=
  ⟨base.physical + trips * pitch.physical, base.record + trips * pitch.record,
    base.syndrome + trips * pitch.syndrome, base.logical + trips * pitch.logical⟩

def schedule (base pitch : Bases) (trips : Nat) (bands : Nat → DynamicFileScope.Bands) :
    DynamicFileScope.Bands :=
  ⟨ResourceComposition.schedule base.physical pitch.physical trips (fun i ↦ (bands i).physical),
    ResourceComposition.schedule base.record pitch.record trips (fun i ↦ (bands i).records),
    ResourceComposition.schedule base.syndrome pitch.syndrome trips (fun i ↦ (bands i).syndrome),
    ResourceComposition.schedule base.logical pitch.logical trips (fun i ↦ (bands i).logical)⟩

theorem pitch_room (accepted : pitches v lo hi demand pitch = true)
    (env : Environment) (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    Ordered (bases (EnvironmentTransport.bind env v (env.eval lo + i)) {} demand)
      (bases env {} pitch) := by
  simp only [pitches, Bool.and_eq_true] at accepted
  have bounded {a b : IdxExpr} (h : pitchCheck v lo hi a b = true) :
      (EnvironmentTransport.bind env v (env.eval lo + i)).eval a ≤ env.eval b := by
    rw [CallBinderSubstitution.bound_eval]
    exact pitch_bound h _ _ _ (by change env.eval lo ≤ env.eval lo + i; omega)
      (by change env.eval lo + i < env.eval hi; omega)
  simp only [Ordered, bases, Nat.zero_add]
  exact ⟨bounded accepted.1.1.2, bounded accepted.2,
    bounded accepted.1.1.1, bounded accepted.1.2⟩

theorem windows (accepted : pitches v lo hi demand pitch = true)
    (env : Environment) (base : Bases) (bands : Nat → DynamicFileScope.Bands)
    (localValid : ∀ i < env.eval hi - env.eval lo,
      Windows {} (bases (EnvironmentTransport.bind env v (env.eval lo + i)) {} demand) (bands i)) :
    Windows base (advance base (bases env {} pitch) (env.eval hi - env.eval lo))
      (schedule base (bases env {} pitch) (env.eval hi - env.eval lo) bands) := by
  have room i hi := pitch_room accepted env i hi
  have widen {a b : Nat} {xs : List TargetExecution.Pair}
      (h : Window 0 a xs) (bound : a ≤ b) : Window 0 b xs :=
    ⟨fun x hx ↦ ⟨(h.1 x hx).1, (h.1 x hx).2.1, (h.1 x hx).2.2.trans bound⟩, h.2⟩
  refine ⟨?_, scheduled _ _ _ _ (fun i hi ↦ widen (localValid i hi).physical (room i hi).1),
    scheduled _ _ _ _ (fun i hi ↦ widen (localValid i hi).records (room i hi).2.1),
    scheduled _ _ _ _ (fun i hi ↦ widen (localValid i hi).syndrome (room i hi).2.2.1),
    scheduled _ _ _ _ (fun i hi ↦ widen (localValid i hi).logical (room i hi).2.2.2)⟩
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

#verify_clean scheduled
#verify_clean pitch_room
#verify_clean windows
end FormalRV.Compile.NativePlanLoopWindows
