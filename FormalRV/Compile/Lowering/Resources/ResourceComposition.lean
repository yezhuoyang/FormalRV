import FormalRV.Compile.Lowering.Resources.ResourcePitch

/-!
# Whole-loop reservation checks from local checks

This module derives whole-loop reservation checks from local checks (`schedule`, `schedule_check`,
`schedule_with_prefix`). Each iteration may contain any number of bands, including a nested loop or both
outcomes of retained guards.
-/

namespace FormalRV.Compile.ResourceComposition

open TranslationValidation ResourcePitch

def schedule (base pitch trips : Nat) (localBands : Nat → List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range trips).flatMap fun i ↦ (localBands i).map (band base pitch i)

theorem schedule_check (base pitch trips : Nat) (localBands : Nat → List (Nat × Nat))
    (checked : ∀ i < trips, DynamicFileScope.checkBands pitch (localBands i) = true) :
    DynamicFileScope.checkBands (base + trips * pitch)
      (schedule base pitch trips localBands) = true := by
  have localValid i hi := DynamicFileScope.checkBands_sound (checked i hi)
  apply decide_eq_true
  constructor
  · intro span hs
    obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨localSpan, hm, rfl⟩ := List.mem_map.mp hs
    have hv := (localValid i (List.mem_range.mp hi)).1 localSpan hm
    exact ⟨ordered hv.1, bounded (List.mem_range.mp hi) hv.2⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi
      apply List.pairwise_map.mpr
      exact (localValid i (List.mem_range.mp hi)).2.imp (fun h ↦ same_trip h)
    · apply List.pairwise_iff_get.mpr
      intro i j hij
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have hi := List.get_mem (List.range trips) i
      have hlt := List.pairwise_iff_get.mp List.pairwise_lt_range i j hij
      exact Or.inl (separated hlt ((localValid _ (List.mem_range.mp hi)).1 a ha).2)

theorem schedule_with_prefix (base pitch trips : Nat) (prior : List (Nat × Nat))
    (localBands : Nat → List (Nat × Nat))
    (old : DynamicFileScope.checkBands base prior = true)
    (checked : ∀ i < trips, DynamicFileScope.checkBands pitch (localBands i) = true) :
    DynamicFileScope.checkBands (base + trips * pitch)
      (prior ++ schedule base pitch trips localBands) = true := by
  have ho := DynamicFileScope.checkBands_sound old
  have hn := DynamicFileScope.checkBands_sound (schedule_check base pitch trips localBands checked)
  apply decide_eq_true
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ⟨(ho.1 a ha).1, (ho.1 a ha).2.trans (Nat.le_add_right _ _)⟩
    · exact hn.1 a ha
  · apply List.pairwise_append.mpr
    refine ⟨ho.2, hn.2, ?_⟩
    intro a ha b hb
    obtain ⟨i, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨span, _, rfl⟩ := List.mem_map.mp hb
    exact Or.inl ((ho.1 a ha).2.trans (by dsimp [band]; omega))

#verify_clean schedule_check
#verify_clean schedule_with_prefix

end FormalRV.Compile.ResourceComposition
