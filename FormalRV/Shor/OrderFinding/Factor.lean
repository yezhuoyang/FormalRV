import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.OrderAndContinuedFractionDefs

/-!
# From the order to a factor

Order finding returns the order `r` of `a` modulo `N`. If `r` is even and `a^(r/2)` is not `-1`
modulo `N`, then `gcd (a^(r/2) - 1) N` is a proper factor of `N`: `N` divides
`(a^(r/2) - 1)(a^(r/2) + 1)` and neither of the two. That at least half of all `a` satisfy the two
conditions, for an odd `N` with two different prime factors, is not proved here.
-/

namespace FormalRV.Shor.OrderFinding

open FormalRV.SQIRPort (Order)

/-- **An even order gives a factor**, unless `a^(r/2) ≡ -1`. -/
theorem factor_of_order {a r N : ℕ} (hN : 1 < N) (hr : Order a r N) (heven : 2 ∣ r)
    (hne : ¬ N ∣ a ^ (r / 2) + 1) :
    1 < Nat.gcd (a ^ (r / 2) - 1) N ∧ Nat.gcd (a ^ (r / 2) - 1) N < N ∧
      Nat.gcd (a ^ (r / 2) - 1) N ∣ N := by
  obtain ⟨hpos, hone, hmin⟩ := hr
  obtain ⟨s, rfl⟩ := heven
  rw [Nat.mul_div_cancel_left s two_pos] at hne ⊢
  have hs : 0 < s := by omega
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ by
    simp [h, hpos.ne'] at hone
  have hx : 1 ≤ a ^ s := Nat.one_le_pow _ _ ha
  have hprod : N ∣ (a ^ s - 1) * (a ^ s + 1) := by
    have h : a ^ (2 * s) - 1 = (a ^ s - 1) * (a ^ s + 1) := by
      rw [mul_comm 2 s, pow_mul, mul_comm, ← Nat.sq_sub_sq, one_pow]
    rw [← h]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).1
      (by rw [Nat.ModEq, hone, Nat.mod_eq_of_lt hN])
  have hnot : ¬ N ∣ a ^ s - 1 := fun h ↦ hmin s hs (by omega) <| by
    have := (Nat.modEq_iff_dvd' hx).2 h
    rw [← this, Nat.mod_eq_of_lt hN]
  refine ⟨?_, ?_, Nat.gcd_dvd_right _ _⟩
  · by_contra h
    have hg : Nat.gcd (a ^ s - 1) N = 1 := by
      have := Nat.gcd_pos_of_pos_right (a ^ s - 1) (by omega : 0 < N)
      omega
    exact hne ((Nat.Coprime.symm hg).dvd_of_dvd_mul_left hprod)
  · refine lt_of_le_of_ne (Nat.gcd_le_right _ (by omega)) fun h ↦ hnot ?_
    exact h ▸ Nat.gcd_dvd_left (a ^ s - 1) N

end FormalRV.Shor.OrderFinding
