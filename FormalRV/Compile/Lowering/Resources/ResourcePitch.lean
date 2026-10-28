import FormalRV.Compile.Execution.Dynamic.DynamicFileScope
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Uniform resource schedules for finite parametric loops

This module gives uniform resource schedules for finite parametric loops: the demand of each iteration may be
an arbitrary table lookup, and its finite supremum `envelope` is a justified envelope, with no monotonicity
assumption (`demand_le`, `envelope_le`). `band`, `ordered`, `bounded`, `separated`, `different_trips`,
`same_trip` and `after_loop` place each trip in its own band, and `uniform_check` checks a schedule;
`zero_endpoint_counterexample` and `shrinking_pitch_counterexample` show where the side conditions are needed.
These semantic summaries do not assert that a bounded supremum is expressible in the target grammar.
-/

namespace FormalRV.Compile.ResourcePitch

open TranslationValidation

def envelope (trips : Nat) (demand : Nat → Nat) : Nat :=
  (Finset.range trips).sup demand

theorem demand_le (h : i < trips) : demand i ≤ envelope trips demand :=
  Finset.le_sup (f := demand) (Finset.mem_range.mpr h)

theorem envelope_le (h : ∀ i < trips, demand i ≤ bound) : envelope trips demand ≤ bound :=
  Finset.sup_le (fun i hi ↦ h i (Finset.mem_range.mp hi))

theorem envelope_zero (demand : Nat → Nat) : envelope 0 demand = 0 := by
  simp [envelope]

def band (base pitch trip : Nat) (span : Nat × Nat) : Nat × Nat :=
  (base + trip * pitch + span.1, base + trip * pitch + span.2)

theorem ordered {span : Nat × Nat} (h : span.1 ≤ span.2) :
    (band base pitch trip span).1 ≤ (band base pitch trip span).2 := by
  exact Nat.add_le_add_left h _

theorem bounded {span : Nat × Nat} (hi : i < trips) (h : span.2 ≤ pitch) :
    (band base pitch i span).2 ≤ base + trips * pitch := by
  have hm := Nat.mul_le_mul_right pitch (show i + 1 ≤ trips by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  dsimp [band]
  omega

theorem separated {span next : Nat × Nat} (hij : i < j) (h : span.2 ≤ pitch) :
    (band base pitch i span).2 ≤ (band base pitch j next).1 := by
  have hm := Nat.mul_le_mul_right pitch (show i + 1 ≤ j by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  dsimp [band]
  omega

theorem different_trips {a b : Nat × Nat} (hij : i ≠ j) (ha : a.2 ≤ pitch) (hb : b.2 ≤ pitch) :
    disjoint (band base pitch i a) (band base pitch j b) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl (separated h ha)
  · exact Or.inr (separated h hb)

theorem same_trip (h : disjoint a b) :
    disjoint (band base pitch i a) (band base pitch i b) := by
  rcases h with h | h
  · exact Or.inl (Nat.add_le_add_left h _)
  · exact Or.inr (Nat.add_le_add_left h _)

theorem after_loop {span next : Nat × Nat} (hi : i < trips) (h : span.2 ≤ pitch) :
    disjoint (band base pitch i span) (band (base + trips * pitch) nextPitch j next) :=
  Or.inl ((bounded hi h).trans (by dsimp [band]; omega))

theorem rebase (outer base pitch i : Nat) (span : Nat × Nat) :
    band outer 0 0 (band base pitch i span) = band (outer + base) pitch i span := by
  simp [band, Nat.add_assoc]

theorem table_schedule (base trips : Nat) (demand : Nat → Nat)
    (i j : Fin trips) (different : i ≠ j) :
    disjoint (band base (envelope trips demand) i.val (0, demand i.val))
      (band base (envelope trips demand) j.val (0, demand j.val)) :=
  different_trips (fun h ↦ different (Fin.ext h)) (demand_le i.isLt) (demand_le j.isLt)

theorem nonzero_lower_bound (lo hi i : Nat) (inside : lo ≤ i ∧ i < hi) :
    i - lo < hi - lo := by omega

theorem descending_trip (hi offset : Nat) (inside : offset < hi) :
    hi - 1 - offset < hi ∧ hi - 1 - (hi - 1 - offset) = offset := by omega

theorem division_bound {a b upper : Nat} (ha : a ≤ upper) : a / b ≤ upper :=
  (Nat.div_le_self a b).trans ha

theorem positive_division_bound (ha : a ≤ upper) (hb : lower ≤ b) (positive : 0 < lower) :
    a / b ≤ upper / lower :=
  (Nat.div_le_div_left hb positive).trans (Nat.div_le_div_right ha)

theorem zero_endpoint_counterexample : ¬ (1 / (1 : Nat) ≤ 1 / (0 : Nat)) := by decide

theorem shrinking_pitch_counterexample :
    ¬ disjoint (band 0 3 0 (0, 3)) (band 0 1 1 (0, 1)) := by decide

theorem uniform_check (base pitch trips : Nat) :
    DynamicFileScope.checkBands (base + trips * pitch)
      ((List.range trips).map (fun i ↦ band base pitch i (0, pitch))) = true := by
  apply decide_eq_true
  constructor
  · intro span hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact ⟨ordered (Nat.zero_le _), bounded (List.mem_range.mp hi) (Nat.le_refl _)⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun h ↦ Or.inl (separated h (Nat.le_refl pitch)))

#verify_clean uniform_check
#verify_clean demand_le
#verify_clean envelope_le
#verify_clean envelope_zero
#verify_clean ordered
#verify_clean bounded
#verify_clean separated
#verify_clean different_trips
#verify_clean same_trip
#verify_clean after_loop
#verify_clean rebase
#verify_clean table_schedule
#verify_clean nonzero_lower_bound
#verify_clean descending_trip
#verify_clean division_bound
#verify_clean positive_division_bound
#verify_clean zero_endpoint_counterexample
#verify_clean shrinking_pitch_counterexample

end FormalRV.Compile.ResourcePitch
