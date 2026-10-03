import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.State.HoareLoop1Value

/-! The table differences telescope modulo the reversible accumulator width.
This algebra is applied to the parsed recurrence in HoareDlogAfter. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareDlogTelescoping
open HoareDlogValues HoareLoop1Lookup HoareLoop1Value HoareDlogTables

def weightedWindows (j w y : Nat) (table : Nat → Nat) : Nat :=
  ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range w,
    if (y / 2 ^ (a * w) % 2 ^ w).testBit b then table (a * w + b) else 0

theorem delta_cast (T : Tables) (p mx my d i k : Nat) :
    (delta T p mx my d i k : ZMod (2 ^ d)) =
      (dAtN T p mx my i k : ZMod (2 ^ d)) - (dPrevN T p mx my i k : ZMod (2 ^ d)) := by
  have hm := Nat.mod_lt (dPrevN T p mx my i k) (Nat.two_pow_pos d)
  rw [delta, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_mod, add_zero]

theorem windowSum_cast (T : Tables) (j p mx my d w i y : Nat) :
    (windowSum T j p mx my d w i y : ZMod (2 ^ d)) =
      (weightedWindows j w y (dAtN T p mx my i) : ZMod (2 ^ d)) -
        (weightedWindows j w y (dPrevN T p mx my i) : ZMod (2 ^ d)) := by
  simp only [windowSum, lookupSum, weightedWindows, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  split <;> simp [delta_cast]

/-- An iteration replaces the previous prime's selected table sum by this prime's
sum. The accumulator has no separately assumed arithmetic transition. -/
theorem iteration_telescopes (T : Tables) (j p mx my d w i y : Nat) :
    (weightedWindows j w y (dPrevN T p mx my i) % 2 ^ d +
      windowSum T j p mx my d w i y) % 2 ^ d =
        weightedWindows j w y (dAtN T p mx my i) % 2 ^ d := by
  have hc : (((weightedWindows j w y (dPrevN T p mx my i) % 2 ^ d +
      windowSum T j p mx my d w i y) % 2 ^ d : Nat) : ZMod (2 ^ d)) =
        (weightedWindows j w y (dAtN T p mx my i) : ZMod (2 ^ d)) := by
    simp only [ZMod.natCast_mod, Nat.cast_add, windowSum_cast]
    ring
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast, Nat.mod_mod] using hv

@[simp] theorem previous_zero (T : Tables) (j p mx my w y : Nat) :
    weightedWindows j w y (dPrevN T p mx my 0) = 0 := by
  simp [weightedWindows, dPrevN]

@[simp] theorem previous_succ (T : Tables) (j p mx my w i y : Nat) :
    weightedWindows j w y (dPrevN T p mx my (i + 1)) =
      weightedWindows j w y (dAtN T p mx my i) := by
  simp only [weightedWindows, dPrevN_succ]

@[simp] theorem current_tail (T : Tables) (j p mx my w y : Nat) :
    weightedWindows j w y (dAtN T p mx my p) = 0 := by
  simp [weightedWindows]

#verify_clean iteration_telescopes
end FormalRV.Audit.Gidney2025.HoareDlogTelescoping
