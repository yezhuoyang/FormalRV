import Mathlib.Data.Nat.Bitwise

/-!
# The guard of a fan-out

`fuse-fanout` guards the fused block by `G = 1-(1-(c/2^lo % 2^n))` (the compiler's printed form
of `[c/2^lo % 2^n ≠ 0]`): the block runs when some trip of the mask window is selected, the
hypothesis `hsel` of `LayoutM.simK_fan_all`. `exists_testBit_window` is that equivalence.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.FanGuard

/-- The guard of a fan-out whose mask is bit `lo + i` of `c`, `i < n`: some trip is selected exactly
when the window of `n` bits of `c` from bit `lo` is not zero. -/
theorem exists_testBit_window (c lo n : ℕ) :
    (∃ i < n, c.testBit (lo + i) = true) ↔ c / 2 ^ lo % 2 ^ n ≠ 0 := by
  constructor
  · rintro ⟨i, hi, hb⟩ h0
    have : (c / 2 ^ lo % 2 ^ n).testBit i = true := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i lo]
      simp [hi, hb]
    rw [h0] at this
    simp at this
  · intro h
    obtain ⟨i, hb⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨i, hb.1, by rw [Nat.add_comm]; exact hb.2⟩

/-- The printed guard `1 - (1 - x)` is the bracket `[x ≠ 0]`. -/
theorem guard_eval (x : ℕ) : 1 - (1 - x) = if x = 0 then 0 else 1 := by
  split_ifs <;> omega

/-- **The printed guard of a fan-out**, `1 - (1 - c / 2^lo % 2^n)`, is `1` exactly when some trip
of the mask window is selected, and `0` otherwise. -/
theorem guard_one_iff (c lo n : ℕ) :
    1 - (1 - c / 2 ^ lo % 2 ^ n) = 1 ↔ ∃ i < n, c.testBit (lo + i) = true := by
  rw [exists_testBit_window]
  generalize c / 2 ^ lo % 2 ^ n = x
  omega

theorem guard_zero_iff (c lo n : ℕ) :
    1 - (1 - c / 2 ^ lo % 2 ^ n) = 0 ↔ ∀ i < n, c.testBit (lo + i) = false := by
  have h := exists_testBit_window c lo n
  constructor
  · intro h0 i hi
    by_contra hb
    have : c / 2 ^ lo % 2 ^ n ≠ 0 := h.mp ⟨i, hi, by simpa using hb⟩
    omega
  · intro hall
    have : c / 2 ^ lo % 2 ^ n = 0 := by
      by_contra hne
      obtain ⟨i, hi, hb⟩ := h.mpr hne
      rw [hall i hi] at hb
      exact Bool.false_ne_true hb
    rw [this]

end FormalRV.Compile.Passes.FanGuard
