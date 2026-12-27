import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.State.HoareLoop1Value

/-!
# Telescoping of the discrete-log table differences

This module shows that the table differences telescope modulo the reversible accumulator width:
`iteration_telescopes` states that an iteration replaces the selected table sum of the previous prime by
that of this prime, with no separately assumed arithmetic transition for the accumulator. `HoareDlogAfter`
applies this algebra to the parsed recurrence.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareDlogTelescoping
open HoareDlogValues HoareLoop1Lookup HoareLoop1Value HoareDlogTables

/-- The table rows selected by the exponent word: window `a` reads its row at the address
`y / 2^(a*w) % 2^w`. -/
def weightedWindows (j w y : Nat) (table : Nat → Nat → Nat) : Nat :=
  ∑ a ∈ Finset.range j, table a (y / 2 ^ (a * w) % 2 ^ w)

theorem delta_cast (T : Tables) (p W1 d w i j a : Nat) :
    (delta T p W1 d w i j a : ZMod (2 ^ d)) =
      (dAtN T p W1 w i j a : ZMod (2 ^ d)) - (dPrevN T p W1 w i j a : ZMod (2 ^ d)) := by
  have hm := Nat.mod_lt (dPrevN T p W1 w i j a) (Nat.two_pow_pos d)
  rw [delta, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_mod, add_zero]

theorem windowSum_cast (T : Tables) (j p W1 d w i y : Nat) :
    (windowSum T j p W1 d w i y : ZMod (2 ^ d)) =
      (weightedWindows j w y (dAtN T p W1 w i) : ZMod (2 ^ d)) -
        (weightedWindows j w y (dPrevN T p W1 w i) : ZMod (2 ^ d)) := by
  simp only [windowSum, weightedWindows, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ delta_cast T p W1 d w i a _

/-- An iteration replaces the selected table sum of the previous prime by that of this prime.
The accumulator has no separately assumed arithmetic transition. -/
theorem iteration_telescopes (T : Tables) (j p W1 d w i y : Nat) :
    (weightedWindows j w y (dPrevN T p W1 w i) % 2 ^ d +
      windowSum T j p W1 d w i y) % 2 ^ d =
        weightedWindows j w y (dAtN T p W1 w i) % 2 ^ d := by
  have hc : (((weightedWindows j w y (dPrevN T p W1 w i) % 2 ^ d +
      windowSum T j p W1 d w i y) % 2 ^ d : Nat) : ZMod (2 ^ d)) =
        (weightedWindows j w y (dAtN T p W1 w i) : ZMod (2 ^ d)) := by
    simp only [ZMod.natCast_mod, Nat.cast_add, windowSum_cast]
    ring
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast, Nat.mod_mod] using! hv

@[simp] theorem previous_zero (T : Tables) (j p W1 w y : Nat) :
    weightedWindows j w y (dPrevN T p W1 w 0) = 0 := by
  simp [weightedWindows, dPrevN]

@[simp] theorem previous_succ (T : Tables) (j p W1 w i y : Nat) :
    weightedWindows j w y (dPrevN T p W1 w (i + 1)) =
      weightedWindows j w y (dAtN T p W1 w i) := by
  simp only [weightedWindows, dPrevN_succ]

@[simp] theorem current_tail (T : Tables) (j p W1 w y : Nat) :
    weightedWindows j w y (dAtN T p W1 w p) = 0 := by
  simp [weightedWindows]

#verify_clean iteration_telescopes
end FormalRV.Audit.Gidney2025.HoareDlogTelescoping
