import FormalRV.Shor.EkeraHastad.EkeraEndToEnd
import FormalRV.Shor.CFS.EkeraFibreEnergy

/-!
# Ekerå–Håstad success probability on the nonzero event

This module proves that the Ekerå–Håstad integer-label distribution has probability at least `1/8` of a
good pair after excluding first word zero (`eh_nonzero_good_probability_ge_eighth`,
`eh_nonzero_good_event_ge_eighth`, with the `1/6` forms `eh_nonzero_good_probability_ge_sixth` and
`eh_nonzero_good_event_ge_sixth`). This strengthens `ehShor_per_run_ge_eighth` to match the nonzero event
declared by the audit sources.

The proof reuses the good-pair count and the fibre-count inequality. Removing zero loses one generic
lower-bound term. The distinct good first word `2^m` has zero centered residue (`special_word_good`,
`special_word_residue_zero`), so its phases agree exactly and it supplies two such terms
(`ehProb_ge_double_of_zero`). This is an analytic theorem, not a modular-oracle or parsed-program
correctness claim.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.NonzeroSuccess

open scoped BigOperators
open Classical
open FormalRV.CFS.EkeraLemma7
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd
open FormalRV.Shor.EkeraHastad.EkeraCombinatorics

private theorem fibre_prefactor (ℓ m : Nat) (r : ℝ) :
    r * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) =
      (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) *
        (r / 4 * (2 : ℝ) ^ (ℓ + m) * ((2 : ℝ) ^ ℓ) ^ 2) := by
  rw [show (-(ℓ + m + 2 : ℤ)) = -((ℓ + m + 2 : Nat) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast]
  rw [show 2 * (2 * ℓ + m) = (ℓ + m) * 2 + ℓ * 2 by omega]
  simp only [pow_add, pow_mul]
  field_simp
  ring

/-- Exact fibre energy improves the existing good-pair probability floor by `4/3`. -/
theorem ehProb_ge_third_of_good (ℓ m d j k : Nat) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m)
    (hd : d < 2 ^ m) (hg : EHGoodPair m ℓ d j k) :
    (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProb ℓ m d j k := by
  have hper (e : ℤ) : ((ehBe ℓ m d e).card : ℝ) ^ 2 / 2 ≤
      Complex.normSq (∑ b ∈ ehBe ℓ m d e,
        Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) *
          ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) *
          ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) *
          Complex.I)) := by
    apply sum_unit_vectors_sq_ge
    intro b hb
    exact good_pair_angle_le ℓ m hℓ hm b
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) _ hg
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ ehE ℓ m) ↦ hper e)
  rw [← Finset.sum_div] at hsum
  have henergy := eh_fibre_energy_ge ℓ m d hd
  rw [fibre_prefactor, ehProb]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

/-- At zero residue all phases agree, doubling the strengthened generic floor. -/
theorem ehProb_ge_two_thirds_of_zero (ℓ m d j k : Nat) (hd : d < 2 ^ m)
    (hz : cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) = 0) :
    (8 / 3 : ℝ) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProb ℓ m d j k := by
  have hprob : ehProb ℓ m d j k =
      (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) *
        ∑ e ∈ ehE ℓ m, ((ehBe ℓ m d e).card : ℝ) ^ 2 := by
    unfold ehProb
    simp only [hz, Int.cast_zero, mul_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp [Complex.normSq_apply, pow_two]
  rw [fibre_prefactor, hprob]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num only [show (8 / 3 : ℝ) / 4 = 2 / 3 by norm_num]
  exact eh_fibre_energy_ge ℓ m d hd

/-- Zero residue removes the cosine loss in the existing per-pair bound. -/
theorem ehProb_ge_double_of_zero (ℓ m d j k : ℕ) (hℓ : 1 ≤ ℓ)
    (hdlt : d < 2 ^ m)
    (hz : cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) = 0) :
    2 * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProb ℓ m d j k := by
  have h := ehProb_ge_two_thirds_of_zero ℓ m d j k hdlt hz
  have hb : 0 ≤ (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by positivity
  nlinarith

/-- The witness first word is nonzero and fits as soon as the second register exists. -/
theorem special_word_good (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) :
    2 ^ m ∈ goodOutcomes ℓ m d := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · apply (eh_good_pair_iff d (2 ^ m) m ℓ hm).mpr
    have hz : cresid ((d : ℤ) * (2 ^ m : ℕ)) (2 ^ m) = 0 :=
      Int.bmod_eq_zero_of_dvd (dvd_mul_left _ _)
    rw [hz, abs_zero]
    positivity

/-- Every good partner of the special first word has zero centered residue. -/
theorem special_word_residue_zero (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) :
    cresid ((d : ℤ) * (2 ^ m : ℕ) + 2 ^ m * kPair ℓ m d (2 ^ m))
      (2 ^ (ℓ + m)) = 0 := by
  have hg := kPair_good ℓ m d (2 ^ m) (special_word_good ℓ m d hℓ hm)
  change Int.bmod _ _ = 0
  rw [cresid_reduction_forward d (2 ^ m) m ℓ (kPair ℓ m d (2 ^ m)) hm hg]
  exact Int.bmod_eq_zero_of_dvd (dvd_mul_left _ _)

/-- The nonzero-first-word reference success probability is at least `1/6`. -/
theorem eh_nonzero_good_probability_ge_sixth (ℓ m d : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 6 : ℝ) ≤
      ∑ j ∈ (goodOutcomes ℓ m d).erase 0, ehProb ℓ m d j (kPair ℓ m d j) := by
  classical
  let b : ℝ := (4 / 3) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
  let S := (goodOutcomes ℓ m d).erase 0
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hzero : 0 ∈ goodOutcomes ℓ m d := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.two_pow_pos _), 0, Nat.two_pow_pos _, ?_⟩
    simp [EHGoodPair, cresid]
  have hspecial : 2 ^ m ∈ S :=
    Finset.mem_erase.mpr ⟨(Nat.two_pow_pos m).ne', special_word_good ℓ m d hℓ hm⟩
  have hterm : ∀ j ∈ S,
      b + (if j = 2 ^ m then b else 0) ≤ ehProb ℓ m d j (kPair ℓ m d j) := by
    intro j hj
    by_cases hs : j = 2 ^ m
    · subst j
      simp only [ite_true]
      have h := ehProb_ge_two_thirds_of_zero ℓ m d (2 ^ m)
        (kPair ℓ m d (2 ^ m)) hdlt (special_word_residue_zero ℓ m d hℓ hm)
      dsimp only [b]
      nlinarith
    · simp only [hs, ite_false, add_zero]
      exact ehProb_ge_third_of_good ℓ m d j (kPair ℓ m d j) hℓ hm hdlt
        (kPair_good ℓ m d j (Finset.mem_of_mem_erase hj))
  have hsum : ((S.card : ℝ) + 1) * b ≤
      ∑ j ∈ S, ehProb ℓ m d j (kPair ℓ m d j) := by
    have h := Finset.sum_le_sum hterm
    simpa [Finset.sum_add_distrib, Finset.sum_ite_eq', hspecial,
      nsmul_eq_mul, add_mul] using! h
  have hcard : S.card + 1 = (goodOutcomes ℓ m d).card :=
    Finset.card_erase_add_one hzero
  have hcount := count_good_pairs_lower_bound_general d m ℓ hm hd0 hdlt
  have hcountR : (2 : ℝ) ^ (ℓ + m - 1) ≤ (S.card : ℝ) + 1 := by
    exact_mod_cast (show 2 ^ (ℓ + m - 1) ≤ S.card + 1 by rw [hcard]; exact hcount)
  have hbase : (1 / 8 : ℝ) = (2 : ℝ) ^ (ℓ + m - 1) *
      (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (ℓ + m - 1),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show ((ℓ + m - 1 : ℕ) : ℤ) + -(ℓ + m + 2 : ℤ) = -3 by omega]
    norm_num
  have hnum : (1 / 6 : ℝ) = (2 : ℝ) ^ (ℓ + m - 1) * b := by
    dsimp only [b]
    calc (1 / 6 : ℝ) = (4 / 3) * (1 / 8) := by norm_num
      _ = (4 / 3) * ((2 : ℝ) ^ (ℓ + m - 1) *
          (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))) := by rw [hbase]
      _ = _ := by ring
  rw [hnum]
  exact (mul_le_mul_of_nonneg_right hcountR hb).trans hsum

/-- Exact nonzero-first-word success bound on the established EH probability formula. -/
theorem eh_nonzero_good_probability_ge_eighth (ℓ m d : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤
      ∑ j ∈ (goodOutcomes ℓ m d).erase 0, ehProb ℓ m d j (kPair ℓ m d j) := by
  exact (by norm_num : (1 / 8 : ℝ) ≤ 1 / 6).trans
    (eh_nonzero_good_probability_ge_sixth ℓ m d hℓ hm hd0 hdlt)

/-- Every probability in the existing finite formula is nonnegative. -/
theorem ehProb_nonneg (ℓ m d j k : ℕ) : 0 ≤ ehProb ℓ m d j k := by
  unfold ehProb
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun e _ => Complex.normSq_nonneg _))

/-- The full reference good-pair event has probability at least `1/6`. -/
theorem eh_nonzero_good_event_ge_sixth (ℓ m d : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 6 : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        if EHGoodPair m ℓ d j k ∧ j ≠ 0 then ehProb ℓ m d j k else 0 := by
  classical
  let f : ℕ → ℕ → ℝ := fun j k =>
    if EHGoodPair m ℓ d j k ∧ j ≠ 0 then ehProb ℓ m d j k else 0
  have hnn (j k : ℕ) : 0 ≤ f j k := by
    dsimp [f]
    split_ifs
    · exact ehProb_nonneg ℓ m d j k
    · exact le_rfl
  calc (1 / 6 : ℝ) ≤
      ∑ j ∈ (goodOutcomes ℓ m d).erase 0, ehProb ℓ m d j (kPair ℓ m d j) :=
        eh_nonzero_good_probability_ge_sixth ℓ m d hℓ hm hd0 hdlt
    _ ≤ ∑ j ∈ (goodOutcomes ℓ m d).erase 0, ∑ k ∈ Finset.range (2 ^ ℓ), f j k := by
      apply Finset.sum_le_sum
      intro j hj
      have hjG := Finset.mem_of_mem_erase hj
      have hex := (Finset.mem_filter.mp hjG).2
      have hk : kPair ℓ m d j < 2 ^ ℓ := by
        unfold kPair
        rw [dite_eq_left hex]
        exact hex.choose_spec.1
      have hgood := kPair_good ℓ m d j hjG
      have hj0 := (Finset.mem_erase.mp hj).1
      have hpred : EHGoodPair m ℓ d j (kPair ℓ m d j) ∧ j ≠ 0 := ⟨hgood, hj0⟩
      have h := Finset.single_le_sum (fun k _ => hnn j k) (Finset.mem_range.mpr hk)
      simpa only [f, ite_eq_left hpred] using! h
    _ ≤ ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ), f j k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
      · intro j hj hnot
        exact Finset.sum_nonneg (fun k _ => hnn j k)

/-- The full event sum, using exactly `EHGoodPair ∧ j ≠ 0`, has the same `1/8` floor.
No chosen partner appears in this statement. -/
theorem eh_nonzero_good_event_ge_eighth (ℓ m d : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        if EHGoodPair m ℓ d j k ∧ j ≠ 0 then ehProb ℓ m d j k else 0 := by
  exact (by norm_num : (1 / 8 : ℝ) ≤ 1 / 6).trans
    (eh_nonzero_good_event_ge_sixth ℓ m d hℓ hm hd0 hdlt)

#verify_clean ehProb_ge_third_of_good
#verify_clean ehProb_ge_two_thirds_of_zero
#verify_clean eh_nonzero_good_probability_ge_sixth
#verify_clean eh_nonzero_good_event_ge_sixth
#verify_clean ehProb_ge_double_of_zero
#verify_clean special_word_good
#verify_clean special_word_residue_zero
#verify_clean eh_nonzero_good_probability_ge_eighth
#verify_clean eh_nonzero_good_event_ge_eighth

end FormalRV.Shor.EkeraHastad.NonzeroSuccess
