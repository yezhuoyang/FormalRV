import Mathlib.Tactic
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Verifier.ProofGate

/-!
# Cyclic distance `devNum` on the residues modulo `T`

This module studies the cyclic distance `devNum T a b` of `Gidney2025Residue`, the numerator of the
paper's modular deviation `Δ_T(a - b)`, as a distance on the circle of `T` points. `devNum_cast`
reads it as the smaller of the two integer residues of `a - b`; it is symmetric (`devNum_comm`),
depends on its arguments modulo `T` only (`devNum_mod_left`, `devNum_mod_right`), is invariant under
a common shift (`devNum_add_left`), and is at most `|D|` whenever `a = b + D` up to a multiple of
`T` (`devNum_le_natAbs`).
-/

set_option autoImplicit false

namespace FormalRV.Shor.Program.Gidney2025Residue

/-! ## The cyclic distance `devNum` -/

theorem devNum_comm (T a b : ℕ) : devNum T a b = devNum T b a := by
  simp only [devNum, min_comm]

/-- The cyclic distance modulo a positive `T`, as the smaller of the two integer residues. -/
theorem devNum_cast (T a b : ℕ) (hT : 0 < T) :
    (devNum T a b : ℤ) = min (((a : ℤ) - b) % T) (((b : ℤ) - a) % T) := by
  have key : ∀ x y : ℕ, (((x % T + T - y % T) % T : ℕ) : ℤ) = ((x : ℤ) - y) % T := by
    intro x y
    have hy : y % T ≤ x % T + T := (Nat.mod_lt y hT).le.trans (Nat.le_add_left _ _)
    rw [Int.natCast_emod, Nat.cast_sub hy, Nat.cast_add, Int.natCast_emod, Int.natCast_emod]
    have h : ((x : ℤ) % T + T - (y : ℤ) % T) ≡ (x : ℤ) - y [ZMOD T] := by
      have h1 : ((x : ℤ) % T + T) ≡ (x : ℤ) [ZMOD T] := by
        simpa using (Int.mod_modEq (x : ℤ) T).add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (T : ℤ)))
      exact h1.sub (Int.mod_modEq (y : ℤ) T)
    exact h
  simp only [devNum, Nat.cast_min, key]

/-- `devNum` reads its arguments modulo `T`. -/
theorem devNum_mod_left (T a b : ℕ) : devNum T (a % T) b = devNum T a b := by
  simp only [devNum, Nat.mod_mod]

theorem devNum_mod_right (T a b : ℕ) : devNum T a (b % T) = devNum T a b := by
  simp only [devNum, Nat.mod_mod]

/-- At modulus `0` the distance is `0` (one of the truncated differences is). -/
theorem devNum_zero (a b : ℕ) : devNum 0 a b = 0 := by
  simp only [devNum, Nat.mod_zero, Nat.add_zero]
  omega

/-- The cyclic distance is invariant under a common shift. -/
theorem devNum_add_left (T s a b : ℕ) : devNum T (s + a) (s + b) = devNum T a b := by
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · subst h0; rw [devNum_zero, devNum_zero]
  · have h := devNum_cast T (s + a) (s + b) hT
    rw [show ((s + a : ℕ) : ℤ) - ((s + b : ℕ) : ℤ) = (a : ℤ) - b by push_cast; ring,
      show ((s + b : ℕ) : ℤ) - ((s + a : ℕ) : ℤ) = (b : ℤ) - a by push_cast; ring,
      ← devNum_cast T a b hT] at h
    exact_mod_cast h

private theorem emod_le_self_of_nonneg {D T : ℤ} (hD : 0 ≤ D) (hT : 0 < T) : D % T ≤ D := by
  rw [Int.emod_def]
  have := mul_nonneg hT.le (Int.ediv_nonneg hD hT.le)
  omega

/-- A word that differs from another by an integer `D` up to a multiple of `T` is within cyclic
distance `|D|` of it. -/
theorem devNum_le_natAbs (T a b : ℕ) (D m : ℤ) (h : (a : ℤ) = b + D + T * m) :
    devNum T a b ≤ D.natAbs := by
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · subst h0; rw [devNum_zero]; exact Nat.zero_le _
  · have hTz : (0 : ℤ) < T := by exact_mod_cast hT
    have hc := devNum_cast T a b hT
    have h1 : ((a : ℤ) - b) % T = D % T := by
      rw [show (a : ℤ) - b = D + T * m by rw [h]; ring, Int.add_mul_emod_self_left]
    have h2 : ((b : ℤ) - a) % T = (-D) % T := by
      rw [show (b : ℤ) - a = -D + T * (-m) by rw [h]; ring, Int.add_mul_emod_self_left]
    rw [h1, h2] at hc
    have hgoal : (devNum T a b : ℤ) ≤ |D| := by
      rw [hc]
      rcases le_total 0 D with hD | hD
      · exact (min_le_left _ _).trans ((emod_le_self_of_nonneg hD hTz).trans (le_abs_self D))
      · have hD' : 0 ≤ -D := by omega
        exact (min_le_right _ _).trans ((emod_le_self_of_nonneg hD' hTz).trans (neg_le_abs D))
    rw [← Int.natCast_natAbs] at hgoal
    exact_mod_cast hgoal

#verify_clean devNum_cast
#verify_clean devNum_add_left
#verify_clean devNum_le_natAbs

end FormalRV.Shor.Program.Gidney2025Residue
