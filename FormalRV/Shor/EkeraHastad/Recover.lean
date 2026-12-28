import FormalRV.Shor.EkeraHastad.TailBound
import FormalRV.Shor.EkeraHastad.Lattice2D

/-!
# Ekerå's lattice step recovers `d` from one Ekerå–Håstad outcome

An outcome `(j, k)` of the Ekerå–Håstad distribution `ehProb` is *recoverable* when its
argument `α = {dj + 2^m k}_{2^{ℓ+m}}` satisfies `|α| < A` and the lattice
`L_j = {(a, y) : y ≡ a·j (mod 2^{ℓ+m})}` has no nonzero vector shorter than `r₀`
(`NoShort`). Then `(d, α)` is a point of the coset `L_j + (0, 2^m k)` in the disk of radius
`R`, `R² ≥ A² + 2^{2m}`, and that disk holds at most
`πR²/2^{ℓ+m} + 6R/r₀ + 2R·√(2·2^{ℓ+m} + 6√(2^{ℓ+m}) + 9)/2^{ℓ+m} + 1` coset points
(`enumBound`): Ekerå's post-processing enumerates them (Ekerå, DCC 2020, Sect. 4).

`eh_recover`: the non-recoverable outcomes have probability at most
`(41/100)(2^{2m}/A² + 2^m/A) + (2^{2m}/B² + 2^m/B) + 15·r₀²/2^{ℓ+m}` with
`B = 2^{ℓ+m-5}`: the small-angle tail beyond `A`, the Jordan tail beyond `B`, and the
first words `j` with a short vector (`eh_shortvec_le`).
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.Recover

open scoped BigOperators
open Classical
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.TailBound
open FormalRV.Shor.EkeraHastad.Lattice2D

/-- The no-short-vector event of a first word `j`: every multiple `a·j`, `0 < a < r₀`, lies at
least `r₀` from a multiple of `2^n`. -/
def NoShort (n r₀ j : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a < r₀ → (r₀ : ℤ) ≤ |cresid ((a : ℤ) * j) (2 ^ n)|

/-- **No short vector**: under `NoShort`, every nonzero vector of `L_j` has length `≥ r₀`. -/
theorem nrm_ge_of_noShort (n r₀ j : ℕ) (hn : 1 ≤ n) (hr : r₀ ≤ 2 ^ n) (h : NoShort n r₀ j) :
    ∀ w : ℤ × ℤ, InL (2 ^ n) (j : ℤ) w → w ≠ 0 → (r₀ : ℤ) ^ 2 ≤ nrm w := by
  intro w hw hw0
  obtain ⟨a, y⟩ := w
  simp only [InL] at hw
  push_cast at hw
  unfold nrm
  simp only
  have hr' : (r₀ : ℤ) ≤ 2 ^ n := by exact_mod_cast hr
  have hr0 : (0 : ℤ) ≤ r₀ := by positivity
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have hy0 : y ≠ 0 := by intro h0; subst h0; exact hw0 rfl
    simp only [zero_mul, sub_zero] at hw
    obtain ⟨k, hk⟩ := hw
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hy0 hk
    have : (2 : ℤ) ^ n ≤ |y| := by
      rw [hk, abs_mul, abs_of_pos (by positivity)]
      have := Int.one_le_abs hk0
      nlinarith [show (0 : ℤ) < 2 ^ n by positivity]
    nlinarith [sq_abs y, abs_nonneg y]
  · by_cases hbig : (r₀ : ℤ) ≤ |a|
    · nlinarith [sq_abs a, abs_nonneg a, sq_nonneg y]
    · push Not at hbig
      have hna : 0 < a.natAbs := Int.natAbs_pos.mpr ha
      have hnar : a.natAbs < r₀ := by
        have : (a.natAbs : ℤ) < r₀ := by rw [Int.natCast_natAbs]; exact hbig
        exact_mod_cast this
      have hev := h a.natAbs hna hnar
      have hmin := abs_cresid_le_of_dvd (a * j) y n hn (by
        have : ((2 : ℕ) : ℤ) ^ n = (2 : ℤ) ^ n := by push_cast; rfl
        rw [← this]; exact_mod_cast hw)
      have hsign : |cresid (a * j) (2 ^ n)| = |cresid ((a.natAbs : ℤ) * j) (2 ^ n)| := by
        rcases le_or_gt 0 a with h0 | h0
        · rw [Int.natCast_natAbs, abs_of_nonneg h0]
        · rw [Int.natCast_natAbs, abs_of_neg h0, neg_mul, abs_cresid_neg _ n hn]
      have hy : (r₀ : ℤ) ≤ |y| := by linarith
      nlinarith [sq_abs y, abs_nonneg y, sq_nonneg a]

/-- **The short-vector failure**: first words violating `NoShort` have probability at most
`15 r₀²/2^{ℓ+m}`. -/
theorem eh_shortvec_le (ℓ m d r₀ : ℕ) (hℓm : 1 ≤ ℓ + m) (hr : r₀ ≤ 2 ^ m) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if ¬ NoShort (ℓ + m) r₀ j then ehProb ℓ m d j k else 0) ≤
      15 * (r₀ : ℝ) ^ 2 / (2 : ℝ) ^ (ℓ + m) := by
  set M := 2 ^ (ℓ + m)
  set bad := (Finset.range M).filter (fun j ↦ ¬ NoShort (ℓ + m) r₀ j)
  -- the bad words, one multiple at a time
  have hbad : (bad.card : ℝ) ≤ ∑ a ∈ Finset.range r₀, (2 * (r₀ : ℝ) + a) := by
    have hsub : bad ⊆ (Finset.range r₀).biUnion (fun a ↦ (Finset.range M).filter
        (fun j : ℕ ↦ 0 < a ∧ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ))) := by
      intro j hj
      obtain ⟨hjM, hns⟩ := Finset.mem_filter.mp hj
      simp only [NoShort, not_forall, not_le] at hns
      obtain ⟨a, ha0, har, hlt⟩ := hns
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr har,
        Finset.mem_filter.mpr ⟨hjM, ha0, hlt⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range r₀) (t := fun a ↦ (Finset.range M).filter
        (fun j : ℕ ↦ 0 < a ∧ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ)))
    have h3 : ∀ a ∈ Finset.range r₀, (((Finset.range M).filter
        (fun j : ℕ ↦ 0 < a ∧ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ))).card : ℝ) ≤
        2 * (r₀ : ℝ) + a := by
      intro a ha
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp
      · have hc := count_x_le (ℓ + m) m r₀ (by omega) (a : ℤ) (by exact_mod_cast h0.ne')
          (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast
            lt_of_lt_of_le (Finset.mem_range.mp ha) hr)
        have hsub' : (Finset.range M).filter
            (fun j : ℕ ↦ 0 < a ∧ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ)) ⊆
            (Finset.range (2 ^ (ℓ + m))).filter
            (fun j : ℕ ↦ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ)) := by
          intro j hj
          obtain ⟨h1, _, h3⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨h1, h3⟩
        have := (Finset.card_le_card hsub').trans hc
        simp only [Int.natAbs_natCast] at this
        exact_mod_cast this
    calc (bad.card : ℝ) ≤ (∑ a ∈ Finset.range r₀, ((Finset.range M).filter
          (fun j : ℕ ↦ 0 < a ∧ |cresid ((a : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| < (r₀ : ℤ))).card :
          ℕ) := by
          exact_mod_cast h1.trans h2
      _ ≤ _ := by push_cast; exact Finset.sum_le_sum h3
  have hsumA : ∑ a ∈ Finset.range r₀, (2 * (r₀ : ℝ) + a) ≤ 5 / 2 * (r₀ : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := Finset.sum_range_id_mul_two r₀
    have hs : (∑ a ∈ Finset.range r₀, (a : ℝ)) * 2 = r₀ * (r₀ - 1 : ℝ) := by
      have : ((∑ a ∈ Finset.range r₀, a) * 2 : ℕ) = r₀ * (r₀ - 1) := this
      rcases Nat.eq_zero_or_pos r₀ with h | h
      · subst h; simp
      · have := congrArg (fun n : ℕ ↦ (n : ℝ)) this
        push_cast [Nat.cast_sub (show 1 ≤ r₀ by omega)] at this
        exact this
    nlinarith [sq_nonneg (r₀ : ℝ)]
  -- mass of the bad words
  have hrow : ∀ j ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ ℓ),
      (if ¬ NoShort (ℓ + m) r₀ j then ehProb ℓ m d j k else 0) ≤
      (if ¬ NoShort (ℓ + m) r₀ j then 6 / (2 : ℝ) ^ (ℓ + m) else 0) := by
    intro j _
    by_cases h : NoShort (ℓ + m) r₀ j
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true]
      exact eh_marginal_le ℓ m d j hℓm
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc (bad.card : ℝ) * (6 / (2 : ℝ) ^ (ℓ + m)) ≤ 5 / 2 * (r₀ : ℝ) ^ 2 * (6 / (2 : ℝ) ^ (ℓ + m)) :=
        mul_le_mul_of_nonneg_right (hbad.trans hsumA) (by positivity)
    _ = 15 * (r₀ : ℝ) ^ 2 / (2 : ℝ) ^ (ℓ + m) := by ring

/-- **The tight tail at any threshold `A`**. -/
theorem eh_far_tight_A (ℓ m d A : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      41 / 100 * ((2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / A) +
        ((2 : ℝ) ^ (2 * m) / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ) ^ 2 +
          (2 : ℝ) ^ m / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ)) := by
  set B : ℕ := 2 ^ (ℓ + m - 5)
  have hB : 0 < B := by positivity
  have hBc : (32 : ℤ) * B = 2 ^ (ℓ + m) := by
    push_cast [B]; rw [show (32 : ℤ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  have hsplit : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∀ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
        then ehProb ℓ m d j k else 0) +
      (if (B : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) := by
    intro j _ k _
    have h0 : 0 ≤ ehProb ℓ m d j k := by
      unfold ehProb
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    split_ifs <;> first | linarith | omega
  have hsum : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
          then ehProb ℓ m d j k else 0)) +
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if (B : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (hsplit j hj)
  have hband : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
        then ehProb ℓ m d j k else 0) ≤
      41 / 100 * ((2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / A) := by
    refine (Finset.sum_le_sum (fun j _ ↦ eh_row_band_le ℓ m d j A hA)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm], pow_add]
    have hApos : (0 : ℝ) < A := by exact_mod_cast hA
    field_simp
  have hfar := eh_far_le ℓ m d (by omega) B hB
  linarith

/-- The enumeration bound of one outcome. -/
noncomputable def enumBound (n R r₀ : ℕ) : ℝ :=
  Real.pi * (R : ℝ) ^ 2 / ((2 ^ n : ℕ) : ℝ) + 6 * R / r₀ +
    2 * R * Real.sqrt ((2 * 2 ^ n + 6 * Nat.sqrt (2 ^ n) + 9 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) + 1

/-- **Recovery from one run.** With `A² + 4^m ≤ R²`:
* the outcomes that are not close (`|α| < A`) or have a short vector have probability at most
  `(41/100)(4^m/A² + 2^m/A) + (4^m/B² + 2^m/B) + 15 r₀²/2^{ℓ+m}` (`B = 2^{ℓ+m-5}`);
* on the other outcomes, `(d, α)` is one of the lattice points in the disk of radius `R`, and
  there are at most `enumBound` of them. -/
theorem eh_recover (ℓ m d A r₀ R : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hR : A ^ 2 + 4 ^ m ≤ R ^ 2) (hd : d < 2 ^ m) :
    (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if |arg ℓ m d j k| < A ∧ NoShort (ℓ + m) r₀ j then 0 else ehProb ℓ m d j k) ≤
      41 / 100 * ((2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / A) +
        ((2 : ℝ) ^ (2 * m) / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ) ^ 2 +
          (2 : ℝ) ^ m / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ)) +
        15 * (r₀ : ℝ) ^ 2 / (2 : ℝ) ^ (ℓ + m)) ∧
    ∀ j k : ℕ, |arg ℓ m d j k| < A → NoShort (ℓ + m) r₀ j →
      ((d : ℤ), arg ℓ m d j k) ∈ diskPts (2 ^ (ℓ + m)) (j : ℤ) (2 ^ m * k) R ∧
      ((diskPts (2 ^ (ℓ + m)) (j : ℤ) (2 ^ m * k) R).card : ℝ) ≤ enumBound (ℓ + m) R r₀ := by
  refine ⟨?_, ?_⟩
  · have hpt : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∀ k ∈ Finset.range (2 ^ ℓ),
        (if |arg ℓ m d j k| < A ∧ NoShort (ℓ + m) r₀ j then 0 else ehProb ℓ m d j k) ≤
        (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) +
        (if ¬ NoShort (ℓ + m) r₀ j then ehProb ℓ m d j k else 0) := by
      intro j _ k _
      have h0 : 0 ≤ ehProb ℓ m d j k := by
        unfold ehProb
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
      by_cases h1 : |arg ℓ m d j k| < A
      · by_cases h2 : NoShort (ℓ + m) r₀ j
        · rw [ite_eq_left ⟨h1, h2⟩]
          split_ifs <;> linarith
        · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_left h2]
          split_ifs <;> linarith
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left (by omega)]
        split_ifs <;> linarith
    have hs : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if |arg ℓ m d j k| < A ∧ NoShort (ℓ + m) r₀ j then 0 else ehProb ℓ m d j k) ≤
        (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
          (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0)) +
        ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
          (if ¬ NoShort (ℓ + m) r₀ j then ehProb ℓ m d j k else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (hpt j hj)
    have h1 := eh_far_tight_A ℓ m d A hℓm hA
    have h2 := eh_shortvec_le ℓ m d r₀ (by omega) hr
    linarith
  · intro j k hclose hns
    have hn : 1 ≤ ℓ + m := by omega
    have hr' : r₀ ≤ 2 ^ (ℓ + m) := hr.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    set α := arg ℓ m d j k with hαdef
    have hα2 : α ^ 2 < (A : ℤ) ^ 2 := by
      have := abs_nonneg α; nlinarith [sq_abs α]
    have hd2 : (d : ℤ) ^ 2 < 4 ^ m := by
      have : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
      have h4 : (4 : ℤ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]; nlinarith [show (0 : ℤ) ≤ d by positivity]
    have hRz : (A : ℤ) ^ 2 + 4 ^ m ≤ (R : ℤ) ^ 2 := by exact_mod_cast hR
    refine ⟨?_, ?_⟩
    · have hsum : (d : ℤ) ^ 2 + α ^ 2 ≤ (R : ℤ) ^ 2 := by linarith
      have hR0 : (0 : ℤ) ≤ R := by positivity
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_, hsum⟩
      · nlinarith [show (0 : ℤ) ≤ d by positivity]
      · nlinarith [sq_nonneg α, show (0 : ℤ) ≤ d by positivity]
      · nlinarith [sq_nonneg (d : ℤ), abs_nonneg α, sq_abs α]
      · nlinarith [sq_nonneg (d : ℤ), abs_nonneg α, sq_abs α]
      · have := arg_dvd ℓ m d j k
        rw [← hαdef] at this
        push_cast
        have e : α - ((d : ℤ) * j + 2 ^ m * k) = -(((d : ℤ) * j + 2 ^ m * k) - α) := by ring
        rw [e]; exact this.neg_right
    · obtain ⟨b, hbL, hb0, hbmin⟩ := exists_shortest (2 ^ (ℓ + m)) (by positivity) (j : ℤ)
      have hc := card_diskPts_le (2 ^ (ℓ + m)) (by positivity) (j : ℤ) (2 ^ m * k) R b hbL hb0
        hbmin
      have hlow : (r₀ : ℤ) ^ 2 ≤ nrm b := nrm_ge_of_noShort (ℓ + m) r₀ j hn hr' hns b hbL hb0
      obtain ⟨w, hwL, hw0, hwn⟩ := exists_short_vector (2 ^ (ℓ + m)) Nat.one_le_two_pow (j : ℤ)
      have hup : nrm b ≤ ((2 * 2 ^ (ℓ + m) + 6 * Nat.sqrt (2 ^ (ℓ + m)) + 9 : ℕ) : ℤ) := by
        have := (hbmin w hwL hw0).trans hwn
        push_cast; exact this
      have hlowR : (r₀ : ℝ) ≤ Real.sqrt (nrm b : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by exact_mod_cast nrm_nonneg b)]
        exact_mod_cast hlow
      have hupR : Real.sqrt (nrm b : ℝ) ≤
          Real.sqrt ((2 * 2 ^ (ℓ + m) + 6 * Nat.sqrt (2 ^ (ℓ + m)) + 9 : ℕ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast hup
      have hr0R : (0 : ℝ) < r₀ := by exact_mod_cast hr0
      have hM : (0 : ℝ) < ((2 ^ (ℓ + m) : ℕ) : ℝ) := by positivity
      refine hc.trans ?_
      unfold enumBound
      have t1 : 6 * (R : ℝ) / Real.sqrt (nrm b : ℝ) ≤ 6 * R / r₀ :=
        div_le_div_of_nonneg_left (by positivity) hr0R hlowR
      have t2 : 2 * (R : ℝ) * Real.sqrt (nrm b : ℝ) / ((2 ^ (ℓ + m) : ℕ) : ℝ) ≤
          2 * R * Real.sqrt ((2 * 2 ^ (ℓ + m) + 6 * Nat.sqrt (2 ^ (ℓ + m)) + 9 : ℕ) : ℝ) /
            ((2 ^ (ℓ + m) : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_right _ hM.le
        exact mul_le_mul_of_nonneg_left hupR (by positivity)
      linarith

/-! ## The event and its bound, named -/

/-- **The recoverable event** of an outcome `(j, k)`: the argument `{dj + 2^m k}_{2^{ℓ+m}}` is
below `A` in absolute value, and `L_j` has no nonzero vector shorter than `r₀`. -/
def Recoverable (ℓ m d A r₀ j k : ℕ) : Prop := |arg ℓ m d j k| < A ∧ NoShort (ℓ + m) r₀ j

/-- **The failure bound** `(41/100)(2^{2m}/A² + 2^m/A) + (2^{2m}/2^{2(ℓ+m-5)} + 2^m/2^{ℓ+m-5})
+ 15·r₀²/2^{ℓ+m}`, term for term as the audit sources write it. -/
noncomputable def ehTail (ℓ m A r₀ : ℕ) : ℝ :=
  41 / 100 * ((2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / A) +
    ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * (ℓ + m - 5)) + (2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + m - 5)) +
    15 * (r₀ : ℝ) ^ 2 / (2 : ℝ) ^ (ℓ + m)

/-- **The non-recoverable outcomes have probability at most `ehTail`.** -/
theorem eh_unrecoverable_le (ℓ m d A r₀ : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hd : d < 2 ^ m) :
    (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if Recoverable ℓ m d A r₀ j k then 0 else ehProb ℓ m d j k)) ≤ ehTail ℓ m A r₀ := by
  have h4 : (4 : ℕ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hR : A ^ 2 + 4 ^ m ≤ (A + 2 ^ m) ^ 2 := by rw [h4]; nlinarith
  have h := (eh_recover ℓ m d A r₀ (A + 2 ^ m) hℓm hA hr0 hr hR hd).1
  have ht : 41 / 100 * ((2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / A) +
      ((2 : ℝ) ^ (2 * m) / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ) ^ 2 +
        (2 : ℝ) ^ m / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ)) +
      15 * (r₀ : ℝ) ^ 2 / (2 : ℝ) ^ (ℓ + m) = ehTail ℓ m A r₀ := by
    unfold ehTail
    push_cast
    rw [← pow_mul, mul_comm (ℓ + m - 5) 2]
  rw [ht] at h
  convert h using 4
  exact Iff.rfl

/-- **A recoverable outcome is found by the enumeration**: `(d, α)` lies in the disk of radius
`R`, which holds at most `enumBound (ℓ + m) R r₀` candidate points. -/
theorem eh_recoverable_listed (ℓ m d A r₀ R : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hR : A ^ 2 + 4 ^ m ≤ R ^ 2) (hd : d < 2 ^ m) (j k : ℕ)
    (hrec : Recoverable ℓ m d A r₀ j k) :
    ((d : ℤ), arg ℓ m d j k) ∈ diskPts (2 ^ (ℓ + m)) (j : ℤ) (2 ^ m * k) R ∧
      ((diskPts (2 ^ (ℓ + m)) (j : ℤ) (2 ^ m * k) R).card : ℝ) ≤ enumBound (ℓ + m) R r₀ :=
  (eh_recover ℓ m d A r₀ R hℓm hA hr0 hr hR hd).2 j k hrec.1 hrec.2

/-! ## Spending an arithmetic budget -/

/-- The padding guard `4^{B+1}·K ≤ 2^cm` leaves at most `2^{-B}` for a `2·√(K/2^cm)` error. -/
theorem two_sqrt_error_le_pow (K cm B : ℕ) (hbudget : 4 ^ (B + 1) * K ≤ 2 ^ cm) :
    2 * Real.sqrt ((K : ℝ) / (2 : ℝ) ^ cm) ≤ 1 / 2 ^ B := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ cm := by positivity
  have hk : (4 : ℝ) ^ (B + 1) * K ≤ (2 : ℝ) ^ cm := by exact_mod_cast hbudget
  have h4 : ((1 : ℝ) / 2 ^ (B + 1)) ^ 2 = 1 / 4 ^ (B + 1) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hratio : (K : ℝ) / (2 : ℝ) ^ cm ≤ ((1 : ℝ) / 2 ^ (B + 1)) ^ 2 := by
    rw [h4, div_le_div_iff₀ hp (by positivity)]
    linarith
  have hsqrt := (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (B + 1))).2 hratio
  calc 2 * Real.sqrt ((K : ℝ) / (2 : ℝ) ^ cm) ≤ 2 * (1 / 2 ^ (B + 1)) := by linarith
    _ = 1 / 2 ^ B := by rw [pow_succ]; field_simp
#verify_clean nrm_ge_of_noShort
#verify_clean eh_shortvec_le
#verify_clean eh_far_tight_A
#verify_clean eh_recover
#verify_clean eh_unrecoverable_le
#verify_clean eh_recoverable_listed
#verify_clean two_sqrt_error_le_pow

end FormalRV.Shor.EkeraHastad.Recover
