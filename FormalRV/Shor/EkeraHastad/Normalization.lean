import FormalRV.Shor.EkeraHastad.ModularFourier
import FormalRV.Shor.EkeraHastad.Recover

/-!
# The Ekerå–Håstad distribution is a probability distribution

`ehProb ℓ m d j k` is the integer-fibre formula of the Ekerå–Håstad analysis for the outcome
`(j, k)`, `j < 2^(ℓ+m)`, `k < 2^ℓ`. Its total over all outcomes is one whenever `d < 2^m`
(`sum_ehProb_eq_one`): expanding each fibre's squared amplitude into a double sum over `b, b'`,
the `k`-sum is a sum of `2^ℓ`-th roots of unity that vanishes unless `b = b'`
(`sum_roots_of_unity`), and the fibres `e = a − b·d` partition the `2^(ℓ+m) · 2^ℓ` exponent
pairs (`sum_card_ehBe`).

With it, the recoverable event of `Recover.eh_unrecoverable_le` has ideal mass at least
`1 − ehTail` (`recoverable_mass_ge`), with no state or circuit in the statement: the analogue of
`NonzeroSuccess.eh_nonzero_good_event_ge_sixth` for the event single-shot recovery uses.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.Normalization

open scoped BigOperators
open Classical
open FormalRV.CFS.EkeraLemma7 (ehE ehBe)
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.ModularFourier (phase_eq_phase_bmod)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail eh_unrecoverable_le)

/-- A squared sum of unit phases is the double sum of the phase differences. -/
theorem normSq_sum_exp {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ((Complex.normSq (∑ b ∈ s, Complex.exp ((φ b : ℂ) * Complex.I)) : ℝ) : ℂ) =
      ∑ b ∈ s, ∑ b' ∈ s, Complex.exp (((φ b - φ b' : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **The roots of unity sum.** For `|n| < 2^L`, the `2^L` powers of `exp(2πi n / 2^L)` sum to
`2^L` when `n = 0` and to `0` otherwise. -/
theorem sum_roots_of_unity (L : ℕ) (n : ℤ) (hn : |n| < 2 ^ L) :
    ∑ k ∈ Finset.range (2 ^ L),
        Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ L) * n * k : ℝ) : ℂ) * Complex.I) =
      if n = 0 then ((2 : ℂ) ^ L) else 0 := by
  set x : ℂ := Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ L) * n : ℝ) : ℂ) * Complex.I) with hx
  have hpow : ∀ k : ℕ, Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ L) * n * k : ℝ) : ℂ) * Complex.I) =
      x ^ k := by
    intro k
    rw [hx, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hL : ((2 : ℝ) ^ L) ≠ 0 := by positivity
  split_ifs with h0
  · have : x = 1 := by rw [hx, h0]; simp
    simp [this]
  · have hxL : x ^ (2 ^ L) = 1 := by
      rw [hx, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      push_cast
      field_simp
    have hx1 : x ≠ 1 := by
      intro h1
      rw [hx, Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hre : ((2 * Real.pi / (2 : ℝ) ^ L) * n : ℝ) = t * (2 * Real.pi) := by
        have hc : (((2 * Real.pi / (2 : ℝ) ^ L) * n : ℝ) : ℂ) = ((t * (2 * Real.pi) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          rw [ht]; push_cast; ring
        exact_mod_cast hc
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hnt : (n : ℝ) = t * (2 : ℝ) ^ L := by
        field_simp at hre
        nlinarith [hre, hpi]
      have hnt' : n = t * 2 ^ L := by exact_mod_cast hnt
      have ht0 : t ≠ 0 := by rintro rfl; simp at hnt'; exact h0 hnt'
      have : (2 : ℤ) ^ L ≤ |n| := by
        rw [hnt', abs_mul]
        have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht0
        have h3 : (0 : ℤ) < 2 ^ L := by positivity
        rw [abs_of_pos h3]
        nlinarith
      exact absurd hn (not_lt.mpr this)
    rw [geom_sum_eq hx1, hxL, sub_self, zero_div]

/-- `|b − b'| < 2^ℓ` for two members of a fibre. -/
theorem abs_sub_lt_of_mem (ℓ m d : ℕ) (e : ℤ) {b b' : ℕ} (hb : b ∈ ehBe ℓ m d e)
    (hb' : b' ∈ ehBe ℓ m d e) : |((b : ℤ) - b')| < 2 ^ ℓ := by
  simp only [ehBe, Finset.mem_filter, Finset.mem_range] at hb hb'
  have h1 : (b : ℤ) < 2 ^ ℓ := by exact_mod_cast hb.1
  have h2 : (b' : ℤ) < 2 ^ ℓ := by exact_mod_cast hb'.1
  rw [abs_lt]
  constructor <;> omega

/-- **One fibre, summed over the second register.** For each first-register outcome `j`, the
fibre `e`'s squared amplitudes over all `k < 2^ℓ` add up to `2^ℓ` times the fibre's size. -/
theorem sum_k_fibre (ℓ m d j : ℕ) (e : ℤ) :
    ∑ k ∈ Finset.range (2 ^ ℓ),
        Complex.normSq (∑ b ∈ ehBe ℓ m d e,
          Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I)) =
      (2 : ℝ) ^ ℓ * (ehBe ℓ m d e).card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  set θ : ℝ := 2 * Real.pi / (2 : ℝ) ^ (ℓ + m) with hθ
  have hQ : (0 : ℕ) < 2 ^ (ℓ + m) := by positivity
  -- each squared fibre amplitude is the double sum of the phases θ (b − b') (dj + 2^m k)
  have hk : ∀ k : ℕ,
      ((Complex.normSq (∑ b ∈ ehBe ℓ m d e,
          Complex.exp (((θ * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
            : ℝ) : ℂ) =
        ∑ b ∈ ehBe ℓ m d e, ∑ b' ∈ ehBe ℓ m d e,
          Complex.exp (((θ * ((b : ℤ) - b' : ℤ) * ((d : ℤ) * j) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ ℓ) * ((b : ℤ) - b' : ℤ) * k : ℝ) : ℂ)
            * Complex.I) := by
    intro k
    rw [normSq_sum_exp]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hdiff : (θ * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) -
          θ * ((b' : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ)) =
        (2 * Real.pi / ((2 ^ (ℓ + m) : ℕ) : ℝ)) * (((b : ℤ) - b' : ℤ) : ℝ) *
          ((Int.bmod ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) := by
      rw [hθ]; unfold cresid; push_cast; ring
    rw [hdiff, ← phase_eq_phase_bmod _ hQ, ← Complex.exp_add]
    congr 1
    have h2 : ((2 : ℂ) ^ (ℓ + m)) = (2 : ℂ) ^ ℓ * (2 : ℂ) ^ m := pow_add _ _ _
    rw [hθ]
    push_cast
    rw [h2]
    field_simp
  rw [Finset.sum_congr rfl fun k _ ↦ hk k]
  -- the k-sum kills b ≠ b'
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ ↦ (Finset.sum_comm)]
  have hinner : ∀ b ∈ ehBe ℓ m d e, ∀ b' ∈ ehBe ℓ m d e,
      ∑ k ∈ Finset.range (2 ^ ℓ),
        Complex.exp (((θ * ((b : ℤ) - b' : ℤ) * ((d : ℤ) * j) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ ℓ) * ((b : ℤ) - b' : ℤ) * k : ℝ) : ℂ)
            * Complex.I) =
        if b = b' then (2 : ℂ) ^ ℓ else 0 := by
    intro b hb b' hb'
    rw [← Finset.mul_sum, sum_roots_of_unity ℓ _ (abs_sub_lt_of_mem ℓ m d e hb hb')]
    by_cases hbb : b = b'
    · subst hbb; simp
    · have : ((b : ℤ) - b') ≠ 0 := by omega
      simp [this, hbb]
  rw [Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun b' hb' ↦ hinner b hb b' hb']
  simp only [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun b hb ↦ if_pos hb, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- **The fibres partition the exponent pairs.** When `d < 2^m`, every `e = a − b·d` of an
exponent pair `a < 2^(ℓ+m)`, `b < 2^ℓ` lies in `ehE`, so the fibres hold `2^(2ℓ+m)` pairs. -/
theorem sum_card_ehBe (ℓ m d : ℕ) (hd : d < 2 ^ m) :
    ∑ e ∈ ehE ℓ m, ((ehBe ℓ m d e).card : ℝ) = (2 : ℝ) ^ (2 * ℓ + m) := by
  have hcount : ∑ e ∈ ehE ℓ m, (ehBe ℓ m d e).card = 2 ^ (2 * ℓ + m) := by
    simp only [ehBe, Finset.card_filter]
    rw [Finset.sum_comm]
    have hb : ∀ b ∈ Finset.range (2 ^ ℓ),
        (∑ e ∈ ehE ℓ m, if 0 ≤ e + (b : ℤ) * d ∧ e + (b : ℤ) * d < 2 ^ (ℓ + m) then 1 else 0) =
          2 ^ (ℓ + m) := by
      intro b hb
      rw [Finset.mem_range] at hb
      have hbd : (b : ℤ) * d < 2 ^ (ℓ + m) := by
        have : (b : ℤ) * d < 2 ^ ℓ * 2 ^ m := by
          have h1 : (b : ℤ) < 2 ^ ℓ := by exact_mod_cast hb
          have h2 : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
          have h0 : (0 : ℤ) ≤ b := by positivity
          have h0' : (0 : ℤ) ≤ d := by positivity
          nlinarith
        rwa [← pow_add] at this
      rw [← Finset.card_filter]
      have hset : (ehE ℓ m).filter (fun e ↦ 0 ≤ e + (b : ℤ) * d ∧ e + (b : ℤ) * d < 2 ^ (ℓ + m)) =
          Finset.Ico (-((b : ℤ) * d)) (2 ^ (ℓ + m) - (b : ℤ) * d) := by
        ext e
        simp only [ehE, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
        have : (0 : ℤ) ≤ (b : ℤ) * d := by positivity
        constructor
        · rintro ⟨_, h1, h2⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      rw [hset, Int.card_Ico]
      have : 2 ^ (ℓ + m) - (b : ℤ) * d - -((b : ℤ) * d) = 2 ^ (ℓ + m) := by ring
      rw [this]
      exact_mod_cast Int.toNat_natCast (2 ^ (ℓ + m))
    rw [Finset.sum_congr rfl hb, Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]
    congr 1
    ring
  exact_mod_cast hcount

/-- ★★ **The Ekerå–Håstad distribution sums to one** when `d < 2^m`. -/
theorem sum_ehProb_eq_one (ℓ m d : ℕ) (hd : d < 2 ^ m) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k = 1 := by
  unfold ehProb
  simp_rw [← Finset.mul_sum]
  have hswap : ∀ j ∈ Finset.range (2 ^ (ℓ + m)),
      ∑ k ∈ Finset.range (2 ^ ℓ), ∑ e ∈ ehE ℓ m,
        Complex.normSq (∑ b ∈ ehBe ℓ m d e,
          Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
            * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I)) =
      ∑ e ∈ ehE ℓ m, (2 : ℝ) ^ ℓ * (ehBe ℓ m d e).card := by
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ sum_k_fibre ℓ m d j e
  rw [Finset.sum_congr rfl hswap, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    sum_card_ehBe ℓ m d hd, nsmul_eq_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  have : ℓ + m + (ℓ + (2 * ℓ + m)) = 2 * (2 * ℓ + m) := by ring
  rw [this]
  have hpos : (2 : ℝ) ^ (2 * (2 * ℓ + m)) ≠ 0 := by positivity
  field_simp

/-- ★★★ **The recoverable event's ideal mass.** Under the hypotheses of
`Recover.eh_unrecoverable_le`, the Ekerå–Håstad distribution gives the recoverable event mass at
least `1 − ehTail ℓ m A r₀`. -/
theorem recoverable_mass_ge (ℓ m d A r₀ : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hd : d < 2 ^ m) :
    1 - ehTail ℓ m A r₀ ≤
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        if Recoverable ℓ m d A r₀ j k then ehProb ℓ m d j k else 0 := by
  have htot := sum_ehProb_eq_one ℓ m d hd
  have htail := eh_unrecoverable_le ℓ m d A r₀ hℓm hA hr0 hr hd
  have hsplit : ∀ j k, (if Recoverable ℓ m d A r₀ j k then ehProb ℓ m d j k else 0) =
      ehProb ℓ m d j k - (if Recoverable ℓ m d A r₀ j k then 0 else ehProb ℓ m d j k) := by
    intro j k; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  linarith

#verify_clean sum_ehProb_eq_one
#verify_clean recoverable_mass_ge

end FormalRV.Shor.EkeraHastad.Normalization
