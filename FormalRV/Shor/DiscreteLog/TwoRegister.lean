import FormalRV.QPE.QPETwoNearest

/-!
# Shor's algorithm for discrete logarithms: the two-register outcome distribution

In a cyclic group of order `r` with generator `G` and target `Q = [d]G`, the algorithm prepares
`Σ_{a,b} |a⟩|b⟩|[a]G + [b]Q⟩` on registers of `n1` and `n2` bits and applies the inverse Fourier
transform to each.  On the group's characters the state is a uniform mixture, over `k < r`, of two
independent phase estimations, of the phases `k/r` and `(d·k mod r)/r`:

`dlogProb r d n1 n2 y1 y2 = (1/r)·Σ_{k<r} qpe_prob n1 y1 (k/r) · qpe_prob n2 y2 ((d·k mod r)/r)`.

This module takes that distribution as its definition and bounds the probability of a good pair.
`Audit/IonQ/Semantic/Success/IdealOracle` proves that it is the outcome distribution of the oracle
state.

* `nearest n θ`: the two `n`-bit estimates on either side of `θ`, the estimate after the last
  being `0`; together they have probability at least `8/π²` (`nearest_sum`).
* `Good r d n1 n2 (y1, y2)`: for some `k ≠ 0`, `y1` is one of the two nearest estimates of `k/r`
  and `y2` one of the two nearest of `(d·k mod r)/r`.
* `dlog_good_outcome_prob_ge`: a good pair is read with probability at least `((r − 1)/r)·(8/π²)²`,
  for registers of any width (Mosca's bound; the widths enter the post-processing, not the bound).
* `good_first`: when `2r < 2^n1` the first outcome of a good pair determines `k`, as the rounding of
  `y1·r/2^n1`.
* `good_second`: the second outcome confines `d·k mod r` to an interval of at most `2r/2^n2 + 1`
  integers (cyclically); with `k` known and invertible modulo a prime `r`, the logarithm is one of
  as many candidates.
-/

set_option autoImplicit false

namespace FormalRV.Shor.DiscreteLog

open FormalRV.QPE
open scoped BigOperators

/-- The probability that the algorithm reads `(y1, y2)`: the mixture over the characters `k`. -/
noncomputable def dlogProb (r d n1 n2 y1 y2 : ℕ) : ℝ :=
  (1 / (r : ℝ)) * ∑ k ∈ Finset.range r,
    qpe_prob n1 y1 ((k : ℝ) / r) * qpe_prob n2 y2 (((d * k % r : ℕ) : ℝ) / r)

theorem dlogProb_nonneg (r d n1 n2 y1 y2 : ℕ) : 0 ≤ dlogProb r d n1 n2 y1 y2 := by
  unfold dlogProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (qpe_prob_nonneg _ _ _) (qpe_prob_nonneg _ _ _)

/-- The two `n`-bit estimates on either side of `θ`, modulo `2^n`. -/
noncomputable def nearest (n : ℕ) (θ : ℝ) : Finset ℕ :=
  {⌊(2 : ℝ) ^ n * θ⌋₊ % 2 ^ n, (⌊(2 : ℝ) ^ n * θ⌋₊ + 1) % 2 ^ n}

theorem nearest_lt {n : ℕ} {θ : ℝ} {y : ℕ} (hy : y ∈ nearest n θ) : y < 2 ^ n := by
  unfold nearest at hy
  rcases Finset.mem_insert.mp hy with h | h
  · rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
  · rw [Finset.mem_singleton.mp h]; exact Nat.mod_lt _ (Nat.two_pow_pos n)

/-- **The two nearest estimates have probability at least `8/π²`.** -/
theorem nearest_sum (n : ℕ) (θ : ℝ) (hn : 1 ≤ n) (hθ : 0 ≤ θ) :
    8 / Real.pi ^ 2 ≤ ∑ y ∈ nearest n θ, qpe_prob n y θ := by
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : ⌊(2 : ℝ) ^ n * θ⌋₊ % 2 ^ n ≠ (⌊(2 : ℝ) ^ n * θ⌋₊ + 1) % 2 ^ n := by
    intro h
    have hd : 2 ^ n ∣ ⌊(2 : ℝ) ^ n * θ⌋₊ + 1 - ⌊(2 : ℝ) ^ n * θ⌋₊ :=
      (Nat.modEq_iff_dvd' (Nat.le_succ _)).mp h
    rw [Nat.add_sub_cancel_left] at hd
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
  unfold nearest
  rw [Finset.sum_pair hne]
  exact qpe_prob_two_nearest_mod n θ hθ

/-- A good pair: for some character `k ≠ 0`, each outcome is one of the two nearest estimates of
its phase. -/
def Good (r d n1 n2 : ℕ) (y : ℕ × ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < r ∧ y.1 ∈ nearest n1 ((k : ℝ) / r) ∧
    y.2 ∈ nearest n2 (((d * k % r : ℕ) : ℝ) / r)

open scoped Classical in
/-- The good pairs among the outcomes. -/
noncomputable def goodSet (r d n1 n2 : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ n1) ×ˢ Finset.range (2 ^ n2)).filter (Good r d n1 n2)

open scoped Classical in
theorem mem_goodSet {r d n1 n2 : ℕ} {y : ℕ × ℕ} :
    y ∈ goodSet r d n1 n2 ↔ (y.1 < 2 ^ n1 ∧ y.2 < 2 ^ n2) ∧ Good r d n1 n2 y := by
  unfold goodSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]

/-- **Mosca's bound.**  A good pair is read with probability at least `((r − 1)/r)·(8/π²)²`. -/
theorem dlog_good_outcome_prob_ge (r d n1 n2 : ℕ) (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) :
    ((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2 ≤
      ∑ y ∈ goodSet r d n1 n2, dlogProb r d n1 n2 y.1 y.2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = 8 / Real.pi ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  -- the characters outside, the pairs inside
  have hswap : ∑ y ∈ goodSet (r' + 1) d n1 n2, dlogProb (r' + 1) d n1 n2 y.1 y.2 =
      (1 / ((r' + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (r' + 1), ∑ y ∈ goodSet (r' + 1) d n1 n2,
        qpe_prob n1 y.1 ((k : ℝ) / (r' + 1 : ℕ)) *
          qpe_prob n2 y.2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) := by
    unfold dlogProb
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  -- each character but the trivial one contributes `c²`
  have hk : ∀ k, 0 < k → k < r' + 1 → c ^ 2 ≤ ∑ y ∈ goodSet (r' + 1) d n1 n2,
      qpe_prob n1 y.1 ((k : ℝ) / (r' + 1 : ℕ)) *
        qpe_prob n2 y.2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) := by
    intro k hk0 hkr
    have hsub : nearest n1 ((k : ℝ) / (r' + 1 : ℕ)) ×ˢ
        nearest n2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) ⊆ goodSet (r' + 1) d n1 n2 := by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hy
      exact mem_goodSet.mpr ⟨⟨nearest_lt h1, nearest_lt h2⟩, k, hk0, hkr, h1, h2⟩
    have h1 := nearest_sum n1 ((k : ℝ) / (r' + 1 : ℕ)) hn1 (by positivity)
    have h2 := nearest_sum n2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) hn2 (by positivity)
    rw [← hc] at h1 h2
    calc c ^ 2 = c * c := sq c
      _ ≤ (∑ y ∈ nearest n1 ((k : ℝ) / (r' + 1 : ℕ)), qpe_prob n1 y ((k : ℝ) / (r' + 1 : ℕ))) *
          ∑ y ∈ nearest n2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)),
            qpe_prob n2 y (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) :=
          mul_le_mul h1 h2 hc0 (hc0.trans h1)
      _ = ∑ y ∈ nearest n1 ((k : ℝ) / (r' + 1 : ℕ)) ×ˢ
            nearest n2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)),
          qpe_prob n1 y.1 ((k : ℝ) / (r' + 1 : ℕ)) *
            qpe_prob n2 y.2 (((d * k % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
          mul_nonneg (qpe_prob_nonneg _ _ _) (qpe_prob_nonneg _ _ _)
  rw [Finset.sum_range_succ']
  have hsum : (r' : ℝ) * c ^ 2 ≤ ∑ k ∈ Finset.range r', ∑ y ∈ goodSet (r' + 1) d n1 n2,
      qpe_prob n1 y.1 (((k + 1 : ℕ) : ℝ) / (r' + 1 : ℕ)) *
        qpe_prob n2 y.2 (((d * (k + 1) % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) := by
    calc (r' : ℝ) * c ^ 2 = ∑ _k ∈ Finset.range r', c ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk' ↦
          hk (k + 1) (Nat.succ_pos k) (by have := Finset.mem_range.mp hk'; omega)
  have h0 : 0 ≤ ∑ y ∈ goodSet (r' + 1) d n1 n2,
      qpe_prob n1 y.1 (((0 : ℕ) : ℝ) / (r' + 1 : ℕ)) *
        qpe_prob n2 y.2 (((d * 0 % (r' + 1) : ℕ) : ℝ) / (r' + 1 : ℕ)) :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (qpe_prob_nonneg _ _ _) (qpe_prob_nonneg _ _ _)
  have hr0 : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
  have e : (((r' + 1 : ℕ) : ℝ) - 1) / ((r' + 1 : ℕ) : ℝ) * c ^ 2 =
      1 / ((r' + 1 : ℕ) : ℝ) * ((r' : ℝ) * c ^ 2) := by
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## What a good pair gives the post-processing -/

/-- **The first outcome of a good pair determines the character**, when the first register has
more than one bit beyond the order: `k` is the rounding of `y1·r/2^n1`. -/
theorem good_first (r n1 k y1 : ℕ) (hk : k < r) (h2r : 2 * r < 2 ^ n1)
    (hy : y1 ∈ nearest n1 ((k : ℝ) / r)) :
    k = (2 * y1 * r + 2 ^ n1) / 2 ^ (n1 + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hN0 : (0 : ℝ) < (2 : ℝ) ^ n1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n1 * ((k : ℝ) / r) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  -- `x·r = 2^n1·k`, and `x + 2 < 2^n1`
  have hxr : x * r = (2 : ℝ) ^ n1 * k := by rw [hx]; field_simp
  have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
  have h2r' : (2 : ℝ) * r < (2 : ℝ) ^ n1 := by exact_mod_cast h2r
  have hxlt : x + 2 < (2 : ℝ) ^ n1 := by
    have h1 : (x + 2) * r < (2 : ℝ) ^ n1 * r := by nlinarith
    exact lt_of_mul_lt_mul_right h1 hr0.le
  obtain ⟨f, hf⟩ : ∃ f, f = ⌊x⌋₊ := ⟨_, rfl⟩
  have hfle : (f : ℝ) ≤ x := by rw [hf]; exact Nat.floor_le hx0
  have hflt : x < (f : ℝ) + 1 := by rw [hf]; exact Nat.lt_floor_add_one x
  have hf2 : f + 1 < 2 ^ n1 := by
    have : ((f + 1 : ℕ) : ℝ) < ((2 ^ n1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- the outcome is `f` or `f + 1`, so within one of `x`
  have hy' : (y1 : ℝ) ≤ x + 1 ∧ x ≤ (y1 : ℝ) + 1 := by
    unfold nearest at hy
    rw [← hx, ← hf] at hy
    rcases Finset.mem_insert.mp hy with h | h
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      rw [h]; constructor <;> linarith
    · rw [Finset.mem_singleton.mp h, Nat.mod_eq_of_lt hf2]
      push_cast
      constructor <;> linarith
  -- in the naturals: `k·2^(n1+1) ≤ 2·y1·r + 2^n1 < (k + 1)·2^(n1+1)`
  have hlo : k * 2 ^ (n1 + 1) ≤ 2 * y1 * r + 2 ^ n1 := by
    have : ((k * 2 ^ (n1 + 1) : ℕ) : ℝ) ≤ ((2 * y1 * r + 2 ^ n1 : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ]
      nlinarith [hy'.2, hxr]
    exact_mod_cast this
  have hhi : 2 * y1 * r + 2 ^ n1 < (k + 1) * 2 ^ (n1 + 1) := by
    have : ((2 * y1 * r + 2 ^ n1 : ℕ) : ℝ) < (((k + 1) * 2 ^ (n1 + 1) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ]
      nlinarith [hy'.1, hxr]
    exact_mod_cast this
  exact (Nat.div_eq_of_lt_le hlo hhi).symm

/-- **The second outcome of a good pair confines the phase's numerator to an interval**: with
`t < r` the numerator and `N = 2^n2`, `t·N` is within `r` of `y2·r`, or `y2 = 0` and `t·N` is within
`r` of `r·N` (the estimate after the last).  So `t` lies in an interval of at most `2r/N + 1`
integers. -/
theorem good_second (r n2 t y2 : ℕ) (ht : t < r)
    (hy : y2 ∈ nearest n2 ((t : ℝ) / r)) :
    (y2 * r ≤ t * 2 ^ n2 + r ∧ t * 2 ^ n2 ≤ y2 * r + r) ∨
      (y2 = 0 ∧ r * 2 ^ n2 ≤ t * 2 ^ n2 + r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hN0 : (0 : ℝ) < (2 : ℝ) ^ n2 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n2 * ((t : ℝ) / r) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxr : x * r = (2 : ℝ) ^ n2 * t := by rw [hx]; field_simp
  have ht1 : (t : ℝ) < r := by exact_mod_cast ht
  have hxlt : x < (2 : ℝ) ^ n2 := by
    have h1 : x * r < (2 : ℝ) ^ n2 * r := by rw [hxr]; exact mul_lt_mul_of_pos_left ht1 hN0
    exact lt_of_mul_lt_mul_right h1 hr0.le
  obtain ⟨f, hf⟩ : ∃ f, f = ⌊x⌋₊ := ⟨_, rfl⟩
  have hfle : (f : ℝ) ≤ x := by rw [hf]; exact Nat.floor_le hx0
  have hflt : x < (f : ℝ) + 1 := by rw [hf]; exact Nat.lt_floor_add_one x
  have hfN : f < 2 ^ n2 := by
    have : ((f : ℕ) : ℝ) < ((2 ^ n2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- the two real inequalities, in the naturals
  have hlo : f * r ≤ t * 2 ^ n2 := by
    have : ((f * r : ℕ) : ℝ) ≤ ((t * 2 ^ n2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hhi : t * 2 ^ n2 ≤ (f + 1) * r := by
    have : ((t * 2 ^ n2 : ℕ) : ℝ) ≤ (((f + 1) * r : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  unfold nearest at hy
  rw [← hx, ← hf] at hy
  rcases Finset.mem_insert.mp hy with h | h
  · rw [Nat.mod_eq_of_lt hfN] at h
    left
    rw [h]
    constructor <;> nlinarith
  · rw [Finset.mem_singleton] at h
    rcases Nat.lt_or_ge (f + 1) (2 ^ n2) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      left
      rw [h]
      constructor <;> nlinarith
    · have hfe : f + 1 = 2 ^ n2 := by omega
      rw [hfe, Nat.mod_self] at h
      right
      refine ⟨h, ?_⟩
      rw [← hfe]
      nlinarith

#verify_clean nearest_sum
#verify_clean dlog_good_outcome_prob_ge
#verify_clean good_first
#verify_clean good_second

end FormalRV.Shor.DiscreteLog
