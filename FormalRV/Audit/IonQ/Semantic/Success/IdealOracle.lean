import FormalRV.Audit.IonQ.Semantic.Success.ApproximateOracle
import FormalRV.Shor.DiscreteLog.TwoRegister

/-!
# The ideal double-scalar oracle and its outcome distribution

The algorithm's oracle sends the scalars `(a, b)`, of `n1` and `n2` bits, to the group element
`[a]G + [b]Q = [a + d·b]G`, `Q = [d]G` in a group of order `r`.  Here the element is the residue
`(a + d·b) mod r` (the group is cyclic of order `r`, so its elements are the multiples of `G`), the
transform is the inverse Fourier transform of each register applied to the uniform superposition
(`dlogKernel`), and the framework is `ApproximateOracle`'s.

* `dlogKernel_orthogonal`: the transform's columns are orthogonal with squared norm
  `1/2^(n1 + n2)`, the reciprocal of the number of inputs.
* `prob_dlogOracle`: the outcome distribution of the ideal oracle is the mixture of phase
  estimations `Shor.DiscreteLog.dlogProb` (Parseval on the residues modulo `r`).
* `ideal_good`: the ideal oracle reads a good pair with probability at least
  `((r − 1)/r)·(8/π²)²`.
* `approximate_oracle_good`: approximate oracles drawn at random, each exact outside its failing
  inputs, every input failing with probability at most `p`, read a good pair with expected
  probability at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`.  This is the paper's success
  bound before logical errors, with Mosca's bound proved and not assumed.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open Finset FormalRV.QPE FormalRV.Shor.DiscreteLog

/-! ## Characters -/

/-- `exp(2πi·a·k/N)`. -/
noncomputable def ph (N a k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (N : ℂ))

theorem conj_ph (N a k : ℕ) :
    (starRingEnd ℂ) (ph N a k) =
      Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (N : ℂ))) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast,
    map_ofNat]
  ring

/-- **Orthogonality of the characters of `ℤ/N`.** -/
theorem ph_sum (N a a' : ℕ) (hN : 0 < N) (ha : a < N) (ha' : a' < N) :
    ∑ k ∈ range N, ph N a k * (starRingEnd ℂ) (ph N a' k) = if a = a' then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2πi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (a' : ℂ)) / (N : ℂ)) := ⟨_, rfl⟩
  have hterm : ∀ k : ℕ, ph N a k * (starRingEnd ℂ) (ph N a' k) = w ^ k := by
    intro k
    rw [conj_ph, ph, ← Complex.exp_add, hw, ← Complex.exp_natCast_mul]
    congr 1
    field_simp
    ring
  simp only [hterm]
  split_ifs with h
  · have hw1 : w = 1 := by
      rw [hw, h, sub_self, mul_zero, zero_div, Complex.exp_zero]
    rw [hw1]
    simp
  · have hwN : w ^ N = 1 := by
      rw [hw, ← Complex.exp_natCast_mul]
      have e : (N : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) - (a' : ℂ)) / (N : ℂ)) =
          (((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [e, Complex.exp_int_mul_two_pi_mul_I]
    have hw1 : w ≠ 1 := by
      intro h1
      rw [hw, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      field_simp at hn
      have e : (((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) = (((N : ℤ) * n : ℤ) : ℂ) := by
        push_cast
        exact hn
      have e' : (a : ℤ) - (a' : ℤ) = (N : ℤ) * n := by exact_mod_cast e
      have hlt : |(a : ℤ) - (a' : ℤ)| < (N : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      have hz : (a : ℤ) - (a' : ℤ) = 0 :=
        Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) (Dvd.intro n e'.symm) hlt
      exact h (by omega)
    rw [geom_sum_eq hw1, hwN, sub_self, zero_div]

/-- A character depends on its argument modulo `N`. -/
theorem ph_mod (N m k : ℕ) (hN : 0 < N) : ph N (m % N) k = ph N m k := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold ph
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = ((m / N : ℕ) : ℤ) := ⟨_, rfl⟩
  have hm : (m : ℂ) = (N : ℂ) * (q : ℂ) + ((m % N : ℕ) : ℂ) := by
    have := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_add_mod m N)
    simp only [Nat.cast_add, Nat.cast_mul] at this
    rw [hq, Int.cast_natCast]
    exact this.symm
  refine ⟨-(q * (k : ℤ)), ?_⟩
  rw [hm]
  push_cast
  field_simp
  ring

/-! ## The transform -/

/-- One register: the uniform superposition's amplitude times the inverse Fourier transform's,
`(1/2^n)·exp(−2πi·a·y/2^n)`. -/
noncomputable def qftKernel (n : ℕ) (a y : Fin (2 ^ n)) : ℂ :=
  (1 / (2 ^ n : ℂ)) * (starRingEnd ℂ) (ph (2 ^ n) a.val y.val)

/-- The inputs and the outcomes: pairs of an `n1`-bit and an `n2`-bit word. -/
abbrev Pair (n1 n2 : ℕ) : Type := Fin (2 ^ n1) × Fin (2 ^ n2)

/-- The transform of both registers. -/
noncomputable def dlogKernel (n1 n2 : ℕ) (e v : Pair n1 n2) : ℂ :=
  qftKernel n1 e.1 v.1 * qftKernel n2 e.2 v.2

theorem qftKernel_orthogonal (n : ℕ) (a a' : Fin (2 ^ n)) :
    ∑ y, qftKernel n a y * (starRingEnd ℂ) (qftKernel n a' y) =
      if a = a' then (1 / (2 ^ n : ℂ)) else 0 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hN0 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hterm : ∀ y : Fin (2 ^ n), qftKernel n a y * (starRingEnd ℂ) (qftKernel n a' y) =
      (1 / (2 ^ n : ℂ)) ^ 2 * (ph (2 ^ n) a'.val y.val *
      (starRingEnd ℂ) (ph (2 ^ n) a.val y.val)) := by
    intro y
    unfold qftKernel
    simp only [map_mul, map_div₀, map_one, map_pow, map_ofNat, Complex.conj_conj]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range
      (fun k ↦ ph (2 ^ n) a'.val k * (starRingEnd ℂ) (ph (2 ^ n) a.val k)) (2 ^ n),
    ph_sum (2 ^ n) a'.val a.val hN a'.isLt a.isLt]
  by_cases h : a = a'
  · rw [ite_eq_left h, ite_eq_left (show a'.val = a.val by rw [h])]
    push_cast
    field_simp
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Fin.ext h'.symm)), mul_zero]

/-- **The transform's columns are orthogonal**, each of squared norm `1/2^(n1 + n2)`. -/
theorem dlogKernel_orthogonal (n1 n2 : ℕ) :
    Orthogonal (dlogKernel n1 n2) (1 / 2 ^ (n1 + n2)) := by
  intro e e'
  have hterm : ∀ v : Pair n1 n2, dlogKernel n1 n2 e v * (starRingEnd ℂ) (dlogKernel n1 n2 e' v) =
      (qftKernel n1 e.1 v.1 * (starRingEnd ℂ) (qftKernel n1 e'.1 v.1)) *
        (qftKernel n2 e.2 v.2 * (starRingEnd ℂ) (qftKernel n2 e'.2 v.2)) := by
    intro v
    unfold dlogKernel
    rw [map_mul]
    ring
  simp only [hterm, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, qftKernel_orthogonal, qftKernel_orthogonal]
  by_cases h1 : e.1 = e'.1 <;> by_cases h2 : e.2 = e'.2
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Prod.ext h1 h2)]
    push_cast
    rw [pow_add]
    field_simp
  · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h ↦ h2 (congrArg Prod.snd h))]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (congrArg Prod.fst h))]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (congrArg Prod.fst h))]

/-- **One register's transform of a phase is the phase estimation's amplitude.** -/
theorem qftKernel_amp (n : ℕ) (y : Fin (2 ^ n)) (θ : ℝ) :
    ∑ a, qftKernel n a y * Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (θ : ℂ)) =
      qpe_amp n y.val θ := by
  have hN0 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold qpe_amp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold qftKernel
  rw [conj_ph, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-! ## The oracle -/

section Oracle

variable (r d n1 n2 : ℕ)

/-- **The ideal oracle**: the group element `[a + d·b]G`, as a residue modulo the order. -/
noncomputable def dlogOracle (hr : 0 < r) (e : Pair n1 n2) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun z ↦ if z = ⟨(e.1.val + d * e.2.val) % r, Nat.mod_lt _ hr⟩ then 1 else 0

theorem dlogOracle_norm (hr : 0 < r) (e : Pair n1 n2) : ‖dlogOracle r d n1 n2 hr e‖ ≤ 1 := by
  have h : ‖dlogOracle r d n1 n2 hr e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single (⟨(e.1.val + d * e.2.val) % r, Nat.mod_lt _ hr⟩ : Fin r)]
    · simp [dlogOracle]
    · intro z _ hz
      simp [dlogOracle, hz]
    · intro h
      exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (dlogOracle r d n1 n2 hr e)]

/-- The character `k` at the oracle's value splits into a phase for each scalar. -/
theorem ph_oracle (hr : 0 < r) (a b k : ℕ) :
    ph r ((a + d * b) % r) k =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((k : ℝ) / r : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) *
        ((((d * k % r : ℕ) : ℝ) / r : ℝ) : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [ph_mod r _ k hr, ph, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = ((d * k / r : ℕ) : ℤ) := ⟨_, rfl⟩
  have hm : (d : ℂ) * (k : ℂ) = (r : ℂ) * (q : ℂ) + ((d * k % r : ℕ) : ℂ) := by
    have := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_add_mod (d * k) r)
    simp only [Nat.cast_add, Nat.cast_mul] at this
    rw [hq, Int.cast_natCast]
    exact this.symm
  refine ⟨(b : ℤ) * q, ?_⟩
  push_cast
  field_simp
  linear_combination (b : ℂ) * hm

/-- **Parseval on the residues modulo `r`.** -/
theorem parseval_fin (hr : 0 < r) (F : Fin r → ℂ) :
    ∑ z, ‖F z‖ ^ 2 = (1 / (r : ℝ)) * ∑ k ∈ range r, ‖∑ z, F z * ph r z.val k‖ ^ 2 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Complex.ofReal_injective
  have hsq : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * (starRingEnd ℂ) w := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, hsq, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, map_sum, map_mul]
  have hsum : ∑ k ∈ range r, (∑ z, F z * ph r z.val k) *
        ∑ z', (starRingEnd ℂ) (F z') * (starRingEnd ℂ) (ph r z'.val k) =
      ∑ z, ∑ z', F z * (starRingEnd ℂ) (F z') *
        ∑ k ∈ range r, ph r z.val k * (starRingEnd ℂ) (ph r z'.val k) := by
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  simp only [ph_sum r _ _ hr (Fin.isLt _) (Fin.isLt _), Fin.val_inj, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  field_simp

/-- **The probability of one outcome under the ideal oracle** is the mixture of phase
estimations. -/
theorem outcome_dlogOracle (hr : 0 < r) (v : Pair n1 n2) :
    ∑ z, ‖∑ e, dlogKernel n1 n2 e v * dlogOracle r d n1 n2 hr e z‖ ^ 2 =
      dlogProb r d n1 n2 v.1.val v.2.val := by
  rw [parseval_fin r hr, dlogProb]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- the transform at the character `k` is the product of the two amplitudes
  have hF : ∑ z : Fin r, (∑ e, dlogKernel n1 n2 e v * dlogOracle r d n1 n2 hr e z) *
        ph r z.val k =
      qpe_amp n1 v.1.val ((k : ℝ) / r) * qpe_amp n2 v.2.val (((d * k % r : ℕ) : ℝ) / r) := by
    have h1 : ∀ z : Fin r, (∑ e, dlogKernel n1 n2 e v * dlogOracle r d n1 n2 hr e z) *
          ph r z.val k =
        ∑ e : Pair n1 n2, if z = ⟨(e.1.val + d * e.2.val) % r, Nat.mod_lt _ hr⟩ then
          dlogKernel n1 n2 e v * ph r ((e.1.val + d * e.2.val) % r) k else 0 := by
      intro z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [dlogOracle]
      split_ifs with h
      · rw [h]; ring
      · ring
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type, ← qftKernel_amp n1 v.1 ((k : ℝ) / r),
      ← qftKernel_amp n2 v.2 (((d * k % r : ℕ) : ℝ) / r), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ph_oracle r d hr a.val b.val k]
    unfold dlogKernel
    ring
  rw [hF, norm_mul, mul_pow, qpe_prob, qpe_prob, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

/-- **The outcome distribution of the ideal oracle** is `dlogProb`. -/
theorem prob_dlogOracle (hr : 0 < r) (S : Finset (Pair n1 n2)) [DecidablePred (· ∈ S)] :
    prob (dlogKernel n1 n2) S (dlogOracle r d n1 n2 hr) =
      ∑ v ∈ S, dlogProb r d n1 n2 v.1.val v.2.val := by
  unfold prob
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have h1 : ∀ v : Pair n1 n2, ∑ z : Fin r,
        ‖(outOn (dlogKernel n1 n2) S (dlogOracle r d n1 n2 hr)) (v, z)‖ ^ 2 =
      if v ∈ S then dlogProb r d n1 n2 v.1.val v.2.val else 0 := by
    intro v
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, ← outcome_dlogOracle r d n1 n2 hr v]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [outOn, hv]
    · rw [ite_eq_right hv]
      simp [outOn, hv]
  simp only [h1]
  calc (∑ x : Pair n1 n2, if x ∈ S then dlogProb r d n1 n2 x.1.val x.2.val else 0) =
        ∑ x ∈ S, if x ∈ S then dlogProb r d n1 n2 x.1.val x.2.val else 0 :=
        (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ite_eq_right hx).symm
    _ = ∑ x ∈ S, dlogProb r d n1 n2 x.1.val x.2.val := Finset.sum_congr rfl fun x hx ↦
      ite_eq_left hx

open scoped Classical in
/-- The good pairs, as outcomes. -/
noncomputable def goodOutcomes : Finset (Pair n1 n2) :=
  Finset.univ.filter fun v ↦ Good r d n1 n2 (v.1.val, v.2.val)

open scoped Classical in
/-- **The ideal oracle reads a good pair with probability at least `((r − 1)/r)·(8/π²)²`.** -/
theorem ideal_good (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) :
    ((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2 ≤
      prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (dlogOracle r d n1 n2 hr) := by
  rw [prob_dlogOracle]
  refine (dlog_good_outcome_prob_ge r d n1 n2 hr hn1 hn2).trans (le_of_eq ?_)
  unfold goodSet goodOutcomes
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range
      (fun y1 ↦ ∑ y2 ∈ range (2 ^ n2),
        if Good r d n1 n2 (y1, y2) then dlogProb r d n1 n2 y1 y2 else 0) (2 ^ n1)]
  refine Finset.sum_congr rfl fun y1 _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun y2 ↦ if Good r d n1 n2 (y1.val, y2) then dlogProb r d n1 n2 y1.val y2 else 0) (2 ^ n2)]

/-- **Random approximate oracles under the two-register transform**: `expected_prob` with the
transform's normalisation, `(max 0 (√P − 2p))²` for any ideal work states `g` of norm at most
one. -/
theorem dlog_expected_prob {Ω : Type*} [Fintype Ω] {Z : Type*} [Fintype Z]
    (S : Finset (Pair n1 n2)) [DecidablePred (· ∈ S)] (g : Pair n1 n2 → EuclideanSpace ℂ Z)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (h : Ω → Pair n1 n2 → EuclideanSpace ℂ Z) (B : Ω → Finset (Pair n1 n2))
    (hagree : ∀ ω, ∀ e ∉ B ω, g e = h ω e) (hg : ∀ e, ‖g e‖ ≤ 1) (hh : ∀ ω e, ‖h ω e‖ ≤ 1)
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (prob (dlogKernel n1 n2) S g) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * prob (dlogKernel n1 n2) S (h ω) := by
  have hmain := expected_prob (S := S) (dlogKernel_orthogonal n1 n2) (by positivity) g w hw0 hw1
    h B hagree hg hh p hp
  have hcard : (1 : ℝ) / 2 ^ (n1 + n2) * (Fintype.card (Pair n1 n2) : ℝ) = 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [pow_add]
    field_simp
  rw [hcard, Real.sqrt_one, mul_one] at hmain
  exact hmain

open scoped Classical in
/-- **The paper's success bound before logical errors.**  Approximate oracles `h ω` are drawn with
weights `w ω`; each agrees with the ideal oracle outside its failing inputs `B ω`, leaves a work
state of norm at most one on every input, and every input fails with probability at most `p` over
the draw.  A good pair is then read with expected probability at least
`(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. -/
theorem approximate_oracle_good {Ω : Type*} [Fintype Ω] (hr : 0 < r) (hn1 : 1 ≤ n1)
    (hn2 : 1 ≤ n2)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (h : Ω → Pair n1 n2 → EuclideanSpace ℂ (Fin r)) (B : Ω → Finset (Pair n1 n2))
    (hagree : ∀ ω, ∀ e ∉ B ω, dlogOracle r d n1 n2 hr e = h ω e) (hh : ∀ ω e, ‖h ω e‖ ≤ 1)
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (h ω) := by
  refine le_trans ?_ (dlog_expected_prob n1 n2 (goodOutcomes r d n1 n2) (dlogOracle r d n1 n2 hr)
    w hw0 hw1 h B hagree (dlogOracle_norm r d n1 n2 hr) hh p hp)
  have hmono : Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) ≤
      Real.sqrt (prob (dlogKernel n1 n2) (goodOutcomes r d n1 n2) (dlogOracle r d n1 n2 hr)) :=
    Real.sqrt_le_sqrt (ideal_good r d n1 n2 hr hn1 hn2)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2

end Oracle

#verify_clean ph_sum
#verify_clean dlogKernel_orthogonal
#verify_clean qftKernel_amp
#verify_clean parseval_fin
#verify_clean outcome_dlogOracle
#verify_clean prob_dlogOracle
#verify_clean ideal_good
#verify_clean dlog_expected_prob
#verify_clean approximate_oracle_good

end FormalRV.Audit.IonQ.Success
