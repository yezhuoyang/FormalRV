import FormalRV.QPE.QPEAmplitude
import FormalRV.Verifier.ProofGate

/-!
# The two nearest estimates of a phase: probability at least `8/π²`

`QPEAmplitude` bounds the probability of the nearest `m`-bit estimate of a phase by `4/π²`.  The
two estimates on either side of the phase, `y` and `y + 1` with `y ≤ 2^m·θ ≤ y + 1`, together have
probability at least `8/π²` (`qpe_prob_two_nearest`), the bound of Cleve, Ekert, Macchiavello and
Mosca that Shor's algorithm for discrete logarithms uses on each of its two registers.

* `qpe_prob_ge_sinc`: for a discrepancy `0 < |φ| < 1`, the probability of the outcome is at least
  `sin²(πφ)/(πφ)²`.
* `cos_sq_two_nearest`: `(1 − 4t²)² ≤ cos²(πt)·(1 + 4t²)` for `|t| < 1/2`, the inequality
  `sin²(πφ)·(1/φ² + 1/(1 − φ)²) ≥ 8` at `φ = t + 1/2`.
* `qpe_prob_mod`: the probability depends on the outcome modulo `2^m` only, so the estimate above
  the last one is the outcome `0` (`qpe_prob_two_nearest_mod`).
-/

set_option autoImplicit false

namespace FormalRV.Framework

/-! ## The outcome modulo `2^m` -/

/-- The amplitude depends on the outcome modulo `2^m`. -/
theorem qpe_amp_add_mul_pow (m y j : Nat) (θ : ℝ) :
    qpe_amp m (y + j * 2 ^ m) θ = qpe_amp m y θ := by
  unfold qpe_amp
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) *
        ((θ : ℂ) - ((y + j * 2 ^ m : ℕ) : ℂ) / (2 ^ m : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) * ((θ : ℂ) - (y : ℂ) / (2 ^ m : ℂ)) +
        ((-((x.val * j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The probability depends on the outcome modulo `2^m`. -/
theorem qpe_prob_mod (m a : Nat) (θ : ℝ) : qpe_prob m (a % 2 ^ m) θ = qpe_prob m a θ := by
  unfold qpe_prob
  conv_rhs => rw [← Nat.mod_add_div a (2 ^ m), Nat.mul_comm (2 ^ m)]
  rw [qpe_amp_add_mul_pow]

/-! ## The squared sinc bound -/

/-- The discrepancy of the next outcome. -/
theorem qpe_phase_discrepancy_succ (m y : Nat) (θ : ℝ) :
    qpe_phase_discrepancy m (y + 1) θ = qpe_phase_discrepancy m y θ - 1 := by
  unfold qpe_phase_discrepancy
  push_cast
  ring

/-- **The squared sinc bound**: an outcome whose discrepancy `φ = 2^m·θ − y` has `0 < |φ| < 1`
has probability at least `sin²(πφ)/(πφ)²`. -/
theorem qpe_prob_ge_sinc (m y : Nat) (θ : ℝ) (h0 : qpe_phase_discrepancy m y θ ≠ 0)
    (h1 : |qpe_phase_discrepancy m y θ| < 1) :
    Real.sin (Real.pi * qpe_phase_discrepancy m y θ) ^ 2 /
        (Real.pi ^ 2 * qpe_phase_discrepancy m y θ ^ 2) ≤ qpe_prob m y θ := by
  set φ : ℝ := qpe_phase_discrepancy m y θ with hφ
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hφ0 : 0 < |φ| := abs_pos.mpr h0
  -- the small angle `x = πφ/2^m`
  set x : ℝ := Real.pi * φ / (2 : ℝ) ^ m with hx
  have hxabs : |x| = Real.pi * |φ| / (2 : ℝ) ^ m := by
    rw [hx, abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hN]
  have hxlt : |x| < Real.pi := by
    rw [hxabs, div_lt_iff₀ hN]
    nlinarith
  have hxne : x ≠ 0 := div_ne_zero (mul_ne_zero hπ.ne' h0) hN.ne'
  have hsin_ne : Real.sin x ≠ 0 := fun h ↦
    hxne ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le x])
      (by linarith [le_abs_self x])).mp h)
  have hsin_le : Real.sin x ^ 2 ≤ Real.pi ^ 2 * φ ^ 2 / ((2 : ℝ) ^ m) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := x)
    have h2 : |Real.sin x| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, hxabs, div_pow, mul_pow, sq_abs] at h2
    exact h2
  -- the phase factor is not one
  have hz : Complex.exp (2 * Real.pi * Complex.I * ((θ : ℂ) - (y : ℂ) / (2 ^ m : ℂ))) ≠ 1 := by
    intro heq
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ((θ : ℂ) - (y : ℂ) / (2 ^ m : ℂ))) - 1‖
        = 0 := by rw [heq, sub_self, norm_zero]
    rw [qpe_denom_norm_eq_sin_phase_diff] at hn
    have : |Real.sin x| = 0 := by linarith
    exact hsin_ne (abs_eq_zero.mp this)
  have hnorm : ‖qpe_sum m y θ‖ = |Real.sin (Real.pi * φ)| / |Real.sin x| := qpe_sum_norm m y θ hz
  have hprob : qpe_prob m y θ = (1 / ((2 : ℝ) ^ m) ^ 2) * ‖qpe_sum m y θ‖ ^ 2 := by
    unfold qpe_prob
    rw [qpe_amp_eq_inv_pow_two_mul_sum, Complex.normSq_eq_norm_sq, norm_mul]
    rw [show ‖((1 : ℂ) / (2 : ℂ) ^ m)‖ = 1 / (2 : ℝ) ^ m by
      rw [norm_div, norm_one, norm_pow, Complex.norm_two]]
    rw [mul_pow, div_pow, one_pow]
  rw [hprob, hnorm, div_pow, sq_abs, sq_abs]
  have hs2 : 0 < Real.sin x ^ 2 := by positivity
  have hden : ((2 : ℝ) ^ m) ^ 2 * Real.sin x ^ 2 ≤ Real.pi ^ 2 * φ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsin_le (sq_nonneg ((2 : ℝ) ^ m))
    have e : ((2 : ℝ) ^ m) ^ 2 * (Real.pi ^ 2 * φ ^ 2 / ((2 : ℝ) ^ m) ^ 2) =
        Real.pi ^ 2 * φ ^ 2 := by field_simp
    linarith
  have hrw : 1 / ((2 : ℝ) ^ m) ^ 2 * (Real.sin (Real.pi * φ) ^ 2 / Real.sin x ^ 2) =
      Real.sin (Real.pi * φ) ^ 2 / (((2 : ℝ) ^ m) ^ 2 * Real.sin x ^ 2) := by
    field_simp
  rw [hrw]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-! ## The trigonometric inequality -/

/-- Below `τ = 3/10`, from `cos x ≥ 1 − x²/2`. -/
theorem cos_sq_two_nearest_low (τ : ℝ) (hτ0 : 0 ≤ τ) (h : τ ≤ 3 / 10) :
    (1 - 4 * τ ^ 2) ^ 2 ≤ Real.cos (Real.pi * τ) ^ 2 * (1 + 4 * τ ^ 2) := by
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos (Real.pi * τ) := ⟨_, rfl⟩
  rw [← hc]
  have h1 : 1 - (Real.pi * τ) ^ 2 / 2 ≤ c := hc ▸ Real.one_sub_sq_div_two_le_cos
  have hπsq : Real.pi ^ 2 ≤ 9.8704 := by nlinarith
  have hu0 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hu : τ ^ 2 ≤ 9 / 100 := by nlinarith
  have hl : 1 - 4.9352 * τ ^ 2 ≤ c := by
    have : (Real.pi * τ) ^ 2 / 2 ≤ 4.9352 * τ ^ 2 := by
      rw [mul_pow]
      nlinarith
    linarith
  have hl0 : 0 ≤ 1 - 4.9352 * τ ^ 2 := by linarith
  have hc2 : (1 - 4.9352 * τ ^ 2) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hpoly : (1 - 4 * τ ^ 2) ^ 2 ≤ (1 - 4.9352 * τ ^ 2) ^ 2 * (1 + 4 * τ ^ 2) := by
    obtain ⟨u, hu'⟩ : ∃ u, u = τ ^ 2 := ⟨_, rfl⟩
    rw [← hu'] at hu0 hu ⊢
    linarith [mul_nonneg hu0 (sq_nonneg (9 / 100 - u)), mul_nonneg hu0 (sub_nonneg.2 hu)]
  calc (1 - 4 * τ ^ 2) ^ 2 ≤ (1 - 4.9352 * τ ^ 2) ^ 2 * (1 + 4 * τ ^ 2) := hpoly
    _ ≤ c ^ 2 * (1 + 4 * τ ^ 2) := mul_le_mul_of_nonneg_right hc2 (by positivity)

/-- The polynomial part above `τ = 3/10`, in `v = 1 − 2τ ∈ (0, 4/10]`. -/
theorem two_nearest_poly (v : ℝ) (hv0 : 0 < v) (hv4 : 0 ≤ 4 / 10 - v) :
    (2 - v) ^ 2 ≤ 2.4672555625 * (1 - 0.61686 * v ^ 2) ^ 2 * (2 - 2 * v + v ^ 2) := by
  have hsq1 : 1 - 1.23372 * v ^ 2 ≤ (1 - 0.61686 * v ^ 2) ^ 2 := by
    linarith [sq_nonneg (0.61686 * v ^ 2)]
  have hD : (2 - v) ^ 2 ≤ 2.4672555625 * (1 - 1.23372 * v ^ 2) * (2 - 2 * v + v ^ 2) := by
    linarith [mul_nonneg hv0.le hv4, mul_nonneg hv0.le (mul_nonneg hv4 hv4),
      mul_nonneg (pow_nonneg hv0.le 3) hv4]
  have hq : 0 ≤ 2 - 2 * v + v ^ 2 := by linarith [sq_nonneg (1 - v)]
  calc (2 - v) ^ 2 ≤ 2.4672555625 * (1 - 1.23372 * v ^ 2) * (2 - 2 * v + v ^ 2) := hD
    _ ≤ 2.4672555625 * (1 - 0.61686 * v ^ 2) ^ 2 * (2 - 2 * v + v ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by norm_num)) hq

/-- Above `τ = 3/10`: `cos(πτ) = sin(π(1 − 2τ)/2)` and `sin y > y − y³/4`. -/
theorem cos_sq_two_nearest_high (τ : ℝ) (h : 3 / 10 < τ) (hτ1 : τ < 1 / 2) :
    (1 - 4 * τ ^ 2) ^ 2 ≤ Real.cos (Real.pi * τ) ^ 2 * (1 + 4 * τ ^ 2) := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos (Real.pi * τ) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - 2 * τ := ⟨_, rfl⟩
  have hv0 : 0 < v := by linarith
  have hv4 : 0 ≤ 4 / 10 - v := by linarith
  have hτv : τ = (1 - v) / 2 := by rw [hv]; ring
  obtain ⟨y, hy⟩ : ∃ y, y = Real.pi * v / 2 := ⟨_, rfl⟩
  have hcs : c = Real.sin y := by
    rw [hc, hy, ← Real.sin_pi_div_two_sub, hτv]
    congr 1
    ring
  have hy0 : 0 < y := by rw [hy]; positivity
  have hylo : 1.57075 * v ≤ y := by rw [hy]; nlinarith
  have hyhi : y ≤ 1.5708 * v := by rw [hy]; nlinarith
  have hy1 : y ≤ 1 := by linarith
  have hsin := Real.sin_gt_sub_cube hy0
  have hy3 : 0 ≤ y ^ 3 := by positivity
  have hy2 : y ^ 2 ≤ 2.46742 * v ^ 2 := by nlinarith
  have hvsq : v ^ 2 ≤ 16 / 100 := by nlinarith
  have a0 : 0 ≤ 1 - 0.61686 * v ^ 2 := by linarith
  have hL : 1.57075 * v * (1 - 0.61686 * v ^ 2) ≤ y - y ^ 3 / 4 := by
    have e : y - y ^ 3 / 4 = y * (1 - y ^ 2 / 4) := by ring
    rw [e]
    have a1 : 1 - 0.61686 * v ^ 2 ≤ 1 - y ^ 2 / 4 := by linarith [sq_nonneg v]
    calc 1.57075 * v * (1 - 0.61686 * v ^ 2) ≤ y * (1 - 0.61686 * v ^ 2) :=
          mul_le_mul_of_nonneg_right hylo a0
      _ ≤ y * (1 - y ^ 2 / 4) := mul_le_mul_of_nonneg_left a1 hy0.le
  have hLc : 1.57075 * v * (1 - 0.61686 * v ^ 2) ≤ c := by rw [hcs]; linarith
  have hL0 : 0 ≤ 1.57075 * v * (1 - 0.61686 * v ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hv0.le) a0
  have hc2 : (1.57075 * v * (1 - 0.61686 * v ^ 2)) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hL0 hLc 2
  have key := two_nearest_poly v hv0 hv4
  have e1 : (1 - 4 * τ ^ 2) ^ 2 = v ^ 2 * (2 - v) ^ 2 := by rw [hτv]; ring
  have e2 : (1.57075 * v * (1 - 0.61686 * v ^ 2)) ^ 2 * (1 + 4 * τ ^ 2) =
      v ^ 2 * (2.4672555625 * (1 - 0.61686 * v ^ 2) ^ 2 * (2 - 2 * v + v ^ 2)) := by
    rw [hτv]; ring
  calc (1 - 4 * τ ^ 2) ^ 2 = v ^ 2 * (2 - v) ^ 2 := e1
    _ ≤ v ^ 2 * (2.4672555625 * (1 - 0.61686 * v ^ 2) ^ 2 * (2 - 2 * v + v ^ 2)) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg v)
    _ = (1.57075 * v * (1 - 0.61686 * v ^ 2)) ^ 2 * (1 + 4 * τ ^ 2) := e2.symm
    _ ≤ c ^ 2 * (1 + 4 * τ ^ 2) := mul_le_mul_of_nonneg_right hc2 (by positivity)

/-- `(1 − 4t²)² ≤ cos²(πt)·(1 + 4t²)` for `|t| < 1/2`. -/
theorem cos_sq_two_nearest (t : ℝ) (ht : |t| < 1 / 2) :
    (1 - 4 * t ^ 2) ^ 2 ≤ Real.cos (Real.pi * t) ^ 2 * (1 + 4 * t ^ 2) := by
  have hcos : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rw [← Real.cos_abs (Real.pi * t), abs_mul, abs_of_pos Real.pi_pos]
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [hcos, hsq]
  rcases le_or_gt |t| (3 / 10) with h | h
  · exact cos_sq_two_nearest_low |t| (abs_nonneg t) h
  · exact cos_sq_two_nearest_high |t| h ht

/-! ## The two nearest estimates -/

/-- **The two estimates on either side of a phase have probability at least `8/π²`**: when
`y ≤ 2^m·θ ≤ y + 1`. -/
theorem qpe_prob_two_nearest (m y : Nat) (θ : ℝ) (h0 : 0 ≤ qpe_phase_discrepancy m y θ)
    (h1 : qpe_phase_discrepancy m y θ ≤ 1) :
    8 / Real.pi ^ 2 ≤ qpe_prob m y θ + qpe_prob m (y + 1) θ := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ2 : (0 : ℝ) < Real.pi ^ 2 := pow_pos hπ 2
  have h8 : 8 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one hπ2]
    nlinarith [Real.pi_gt_three]
  set φ : ℝ := qpe_phase_discrepancy m y θ with hφ
  have hsucc : qpe_phase_discrepancy m (y + 1) θ = φ - 1 := qpe_phase_discrepancy_succ m y θ
  have hN : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  rcases eq_or_lt_of_le h0 with h | h
  · -- the phase is `y/2^m`
    have hθ : θ = (y : ℝ) / (2 ^ m : ℝ) := by
      have e : (2 : ℝ) ^ m * θ - (y : ℝ) = 0 := by
        have := h.symm
        rw [hφ] at this
        exact this
      field_simp
      linarith
    rw [qpe_prob_eq_one_of_exact m y θ hθ]
    linarith [qpe_prob_nonneg m (y + 1) θ]
  rcases eq_or_lt_of_le h1 with h' | h'
  · -- the phase is `(y + 1)/2^m`
    have hθ : θ = ((y + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by
      have e : (2 : ℝ) ^ m * θ - (y : ℝ) = 1 := by
        rw [hφ] at h'
        exact h'
      push_cast
      field_simp
      linarith
    rw [qpe_prob_eq_one_of_exact m (y + 1) θ hθ]
    linarith [qpe_prob_nonneg m y θ]
  -- strictly between
  have p0 := qpe_prob_ge_sinc m y θ (ne_of_gt h) (by rw [abs_of_pos h]; exact h')
  have p1 := qpe_prob_ge_sinc m (y + 1) θ (by rw [hsucc]; linarith)
    (by rw [hsucc, abs_of_neg (by linarith)]; linarith)
  rw [hsucc] at p1
  rw [← hφ] at p0
  have hs1 : Real.sin (Real.pi * (φ - 1)) ^ 2 = Real.sin (Real.pi * φ) ^ 2 := by
    rw [show Real.pi * (φ - 1) = Real.pi * φ - Real.pi by ring, Real.sin_sub_pi, neg_sq]
  rw [hs1] at p1
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin (Real.pi * φ) := ⟨_, rfl⟩
  rw [← hs] at p0 p1
  -- the trigonometric inequality at `t = φ − 1/2`
  have htrig := cos_sq_two_nearest (φ - 1 / 2) (by rw [abs_lt]; constructor <;> linarith)
  have hcs : Real.cos (Real.pi * (φ - 1 / 2)) = s := by
    rw [hs, show Real.pi * (φ - 1 / 2) = Real.pi * φ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hcs] at htrig
  have key : 8 * (φ ^ 2 * (1 - φ) ^ 2) ≤ s ^ 2 * (φ ^ 2 + (1 - φ) ^ 2) := by
    have e1 : (1 - 4 * (φ - 1 / 2) ^ 2) ^ 2 = 16 * (φ ^ 2 * (1 - φ) ^ 2) := by ring
    have e2 : 1 + 4 * (φ - 1 / 2) ^ 2 = 2 * (φ ^ 2 + (1 - φ) ^ 2) := by ring
    rw [e1, e2] at htrig
    linarith
  have hφne : φ ≠ 0 := ne_of_gt h
  have hψne : φ - 1 ≠ 0 := by linarith
  have hφ2 : 0 < φ ^ 2 := by positivity
  have hψ2 : 0 < (φ - 1) ^ 2 := by positivity
  have h8' : 8 ≤ s ^ 2 / φ ^ 2 + s ^ 2 / (φ - 1) ^ 2 := by
    rw [div_add_div _ _ hφ2.ne' hψ2.ne', le_div_iff₀ (by positivity)]
    have : (1 - φ) ^ 2 = (φ - 1) ^ 2 := by ring
    rw [this] at key
    linarith
  have hsum : 8 / Real.pi ^ 2 ≤
      s ^ 2 / (Real.pi ^ 2 * φ ^ 2) + s ^ 2 / (Real.pi ^ 2 * (φ - 1) ^ 2) := by
    calc 8 / Real.pi ^ 2 ≤ (s ^ 2 / φ ^ 2 + s ^ 2 / (φ - 1) ^ 2) / Real.pi ^ 2 :=
          div_le_div_of_nonneg_right h8' hπ2.le
      _ = s ^ 2 / (Real.pi ^ 2 * φ ^ 2) + s ^ 2 / (Real.pi ^ 2 * (φ - 1) ^ 2) := by
          field_simp
  linarith

/-- **The two nearest estimates of a phase `θ ≥ 0`, read modulo `2^m`**, have probability at
least `8/π²`: `⌊2^m·θ⌋` and the next outcome, the outcome `0` after the last. -/
theorem qpe_prob_two_nearest_mod (m : Nat) (θ : ℝ) (hθ : 0 ≤ θ) :
    8 / Real.pi ^ 2 ≤ qpe_prob m (⌊(2 : ℝ) ^ m * θ⌋₊ % 2 ^ m) θ +
      qpe_prob m ((⌊(2 : ℝ) ^ m * θ⌋₊ + 1) % 2 ^ m) θ := by
  rw [qpe_prob_mod, qpe_prob_mod]
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ m * θ := by positivity
  apply qpe_prob_two_nearest
  · unfold qpe_phase_discrepancy
    linarith [Nat.floor_le h0]
  · unfold qpe_phase_discrepancy
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * θ)]

#verify_clean qpe_amp_add_mul_pow
#verify_clean qpe_prob_mod
#verify_clean qpe_prob_ge_sinc
#verify_clean cos_sq_two_nearest
#verify_clean qpe_prob_two_nearest
#verify_clean qpe_prob_two_nearest_mod

end FormalRV.Framework
