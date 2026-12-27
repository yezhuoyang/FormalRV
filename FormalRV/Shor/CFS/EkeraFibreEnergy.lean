import FormalRV.Shor.CFS.EkeraLemma7

/-!
# Overlap counts of the Ekerå–Håstad integer fibres

This module gives exact overlap counts for the Ekerå–Håstad integer fibres. Double-counting pairs in each
fibre gives their second moment without the generic Cauchy–Schwarz loss: `eh_pair_fibre_count`,
`eh_fibre_energy` and `eh_fibre_energy_ge`. This is arithmetic about `ehBe`; it introduces no
probability semantics.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.CFS.EkeraLemma7
open scoped BigOperators
open Classical

private theorem sum_distance_last (n : Nat) :
    ∑ i ∈ Finset.range n, |(i : ℝ) - n| = (n : ℝ) * (n + 1) / 2 := by
  have hi : ∀ i ∈ Finset.range n, |(i : ℝ) - n| = (n : ℝ) - i := by
    intro i hi
    rw [abs_of_nonpos (by exact_mod_cast (show (i : ℤ) - n ≤ 0 by
      exact sub_nonpos.mpr (by exact_mod_cast (Finset.mem_range.mp hi).le)))]
    ring
  rw [Finset.sum_congr rfl hi, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hn : n = 0
  · subst n; simp
  have h := Finset.sum_range_id_mul_two n
  have hR : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * (n - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one, Nat.cast_sum] using! congrArg (fun k : Nat ↦ (k : ℝ)) h
  linarith

private theorem sum_pair_distance (n : Nat) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |(i : ℝ) - j| =
      ((n : ℝ) ^ 3 - n) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, sum_distance_last]
    have hs : (∑ j ∈ Finset.range n, |(n : ℝ) - j|) = (n : ℝ) * (n + 1) / 2 := by
      simpa only [abs_sub_comm] using! sum_distance_last n
    rw [hs]
    push_cast
    rw [sub_self, abs_zero]
    ring

/-- Two exponent fibres overlap in an interval of the stated exact length. -/
theorem eh_pair_fibre_count (ℓ m d b c : Nat) (hd : d < 2 ^ m)
    (hb : b < 2 ^ ℓ) (hc : c < 2 ^ ℓ) :
    (((ehE ℓ m).filter (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e)).card : ℝ) =
      (2 : ℝ) ^ (ℓ + m) - d * |(b : ℝ) - c| := by
  have hb0 : (0 : ℤ) ≤ b * d := by positivity
  have hc0 : (0 : ℤ) ≤ c * d := by positivity
  have bound (k : Nat) (hk : k < 2 ^ ℓ) :
      (k : ℤ) * d < (2 : ℤ) ^ (ℓ + m) := by
    have hk' : (k : ℤ) < (2 : ℤ) ^ ℓ := by exact_mod_cast hk
    have hd' : (d : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast hd
    rw [pow_add]
    exact mul_lt_mul' hk'.le hd' (by positivity) (by positivity)
  have hbd := bound b hb
  have hcd := bound c hc
  wlog hbc : b ≤ c generalizing b c
  · have h := this c b hc hb hc0 hb0 hcd hbd (by omega)
    simpa only [and_comm, abs_sub_comm] using! h
  have hprod : (b : ℤ) * d ≤ (c : ℤ) * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hbc) (by positivity)
  have heq : (ehE ℓ m).filter (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e) =
      Finset.Ico (-((b : ℤ) * d)) ((2 : ℤ) ^ (ℓ + m) - c * d) := by
    ext e
    simp only [Finset.mem_filter, ehE, Finset.mem_Ioo, ehBe, Finset.mem_range]
    simp only [hb, hc, true_and, Finset.mem_Ico]
    omega
  have hz : (0 : ℤ) ≤ (2 : ℤ) ^ (ℓ + m) - c * d - -((b : ℤ) * d) := by omega
  have hcard : (((ehE ℓ m).filter
      (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e)).card : ℤ) =
      (2 : ℤ) ^ (ℓ + m) - c * d - -((b : ℤ) * d) := by
    rw [heq, Int.card_Ico, Int.toNat_of_nonneg hz]
  have hR : (((ehE ℓ m).filter
      (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e)).card : ℝ) =
      (2 : ℝ) ^ (ℓ + m) - c * d - -((b : ℝ) * d) := by exact_mod_cast hcard
  rw [hR, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hbc))]
  ring

/-- The exact second moment of the existing integer-fibre cardinalities. -/
theorem eh_fibre_energy (ℓ m d : Nat) (hd : d < 2 ^ m) :
    ∑ e ∈ ehE ℓ m, ((ehBe ℓ m d e).card : ℝ) ^ 2 =
      (2 : ℝ) ^ (ℓ + m) * ((2 : ℝ) ^ ℓ) ^ 2 -
        d * (((2 : ℝ) ^ ℓ) ^ 3 - (2 : ℝ) ^ ℓ) / 3 := by
  have expand (e : ℤ) : ((ehBe ℓ m d e).card : ℝ) ^ 2 =
      ∑ b ∈ Finset.range (2 ^ ℓ), ∑ c ∈ Finset.range (2 ^ ℓ),
        if b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e then (1 : ℝ) else 0 := by
    have h : ((ehBe ℓ m d e).card : ℝ) =
        ∑ b ∈ Finset.range (2 ^ ℓ), if b ∈ ehBe ℓ m d e then (1 : ℝ) else 0 := by
      simp only [ehBe, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro b hb
      simp [Finset.mem_filter, hb]
    rw [pow_two, h, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun e _ ↦ expand e), Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  have card (b c : Nat) : (∑ e ∈ ehE ℓ m,
      if b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e then (1 : ℝ) else 0) =
      (((ehE ℓ m).filter
        (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  simp_rw [card]
  have pairs : (∑ b ∈ Finset.range (2 ^ ℓ), ∑ c ∈ Finset.range (2 ^ ℓ),
      (((ehE ℓ m).filter
        (fun e ↦ b ∈ ehBe ℓ m d e ∧ c ∈ ehBe ℓ m d e)).card : ℝ)) =
      ∑ b ∈ Finset.range (2 ^ ℓ), ∑ c ∈ Finset.range (2 ^ ℓ),
        ((2 : ℝ) ^ (ℓ + m) - d * |(b : ℝ) - c|) := by
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    exact eh_pair_fibre_count ℓ m d b c hd (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hc)
  rw [pairs]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_pair_distance]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- Exact fibre overlaps improve the generic second-moment lower bound. -/
theorem eh_fibre_energy_ge (ℓ m d : Nat) (hd : d < 2 ^ m) :
    (2 / 3 : ℝ) * (2 : ℝ) ^ (ℓ + m) * ((2 : ℝ) ^ ℓ) ^ 2 ≤
      ∑ e ∈ ehE ℓ m, ((ehBe ℓ m d e).card : ℝ) ^ 2 := by
  have hdR : (d : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hd.le
  have hmul := mul_le_mul_of_nonneg_right hdR
    (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ ℓ) ^ 3)
  have hpos : (0 : ℝ) ≤ d * (2 : ℝ) ^ ℓ := by positivity
  rw [eh_fibre_energy ℓ m d hd, pow_add]
  nlinarith

#verify_clean eh_pair_fibre_count
#verify_clean eh_fibre_energy
#verify_clean eh_fibre_energy_ge
end FormalRV.CFS.EkeraLemma7
