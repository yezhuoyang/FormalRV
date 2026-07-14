/-
  FormalRV.QFT.TwoRegisterQFT.Parseval — the (UNNORMALIZED) QFT Parseval / completeness lemma.

  `qftKernel a x j = e^{2πi·x·j/2^a}` is UNNORMALIZED (the `1/√(2^a)` lives in `qftAmp`/`qft2FiberAmp`), so the
  discrete completeness factor is `2^b`, NOT `1`:

    ∑_{k<2^b} qftKernel b y k · conj(qftKernel b y' k) = if y = y' then 2^b else 0      (orthogonality)
    ∑_{k<2^b} ‖∑_{y<2^b} C y · qftKernel b y k‖² = 2^b · ∑_{y<2^b} ‖C y‖²                (Parseval)

  Reusable QFT infrastructure (not CFS-specific).  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.QFT.TwoRegisterQFT.Basic

namespace FormalRV.QFT.TwoRegisterQFT

open scoped BigOperators

/-- `qftKernel b y k = e^{i·(2π·y·k/2^b)}` in explicit `(real)·I` form. -/
theorem qftKernel_eq_exp (b y k : ℕ) :
    qftKernel b y k = Complex.exp (((2 * Real.pi * ((y : ℝ) * (k : ℝ)) / (2 : ℝ) ^ b) : ℝ) * Complex.I) := by
  unfold qftKernel
  rw [show (2 * Real.pi * Complex.I * ((y : ℂ) * (k : ℂ)) / (2 : ℂ) ^ b)
        = (((2 * Real.pi * ((y : ℝ) * (k : ℝ)) / (2 : ℝ) ^ b) : ℝ) : ℂ) * Complex.I from by
    push_cast; ring]

/-- `qftKernel` is a unit phasor: `‖qftKernel a x j‖² = 1`. -/
theorem qftKernel_normSq_eq_one (a x j : ℕ) : Complex.normSq (qftKernel a x j) = 1 := by
  rw [qftKernel_eq_exp, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, Real.exp_zero, one_pow]

/-- **★ QFT roots-of-unity orthogonality.**  For `y, y' < 2^b`,
    `∑_{k<2^b} qftKernel(y,k)·conj(qftKernel(y',k)) = 2^b·[y=y']`. -/
theorem qftKernel_orthogonality (b y y' : ℕ) (hy : y < 2 ^ b) (hy' : y' < 2 ^ b) :
    (∑ k ∈ Finset.range (2 ^ b), qftKernel b y k * (starRingEnd ℂ) (qftKernel b y' k))
      = if y = y' then (2 ^ b : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (((2 * Real.pi * ((y : ℝ) - (y' : ℝ)) / (2 : ℝ) ^ b) : ℝ) * Complex.I) with hω
  -- each summand is `ω ^ k`
  have hterm : ∀ k : ℕ, qftKernel b y k * (starRingEnd ℂ) (qftKernel b y' k) = ω ^ k := by
    intro k
    rw [qftKernel_eq_exp, qftKernel_eq_exp, ← Complex.exp_conj, hω, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases h : y = y'
  · subst h; rw [if_pos rfl]
    have hω1 : ω = 1 := by rw [hω]; norm_num
    rw [hω1]; simp
  · rw [if_neg h]
    -- ω ≠ 1
    have hωne : ω ≠ 1 := by
      rw [hω]; intro hc
      rw [Complex.exp_eq_one_iff] at hc
      obtain ⟨n, hn⟩ := hc
      rw [show (↑n * (2 * (Real.pi : ℂ) * Complex.I)) = ((↑n * 2 * (Real.pi : ℂ)) : ℂ) * Complex.I by ring]
        at hn
      have hθ : ((2 * Real.pi * ((y : ℝ) - (y' : ℝ)) / (2 : ℝ) ^ b : ℝ) : ℂ) = (↑n * 2 * (Real.pi : ℂ)) :=
        mul_right_cancel₀ Complex.I_ne_zero hn
      have hθr : 2 * Real.pi * ((y : ℝ) - (y' : ℝ)) / (2 : ℝ) ^ b = (n : ℝ) * 2 * Real.pi := by
        exact_mod_cast hθ
      have hpipos : (0 : ℝ) < Real.pi := Real.pi_pos
      have h2bpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hyy : (y : ℝ) - (y' : ℝ) = (n : ℝ) * (2 : ℝ) ^ b := by
        field_simp at hθr
        nlinarith [hθr, hpipos, h2bpos]
      -- but |y − y'| < 2^b forces n = 0, contradiction
      have hyb : (y : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast hy
      have hyb' : (y' : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast hy'
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := by positivity
      have hy0' : (0 : ℝ) ≤ (y' : ℝ) := by positivity
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hlt | heq | hgt
        · exfalso
          have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith [hyy, this, h2bpos]
        · exact heq
        · exfalso
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith [hyy, this, h2bpos]
      rw [hn0] at hyy; push_cast at hyy
      have hyeq : (y : ℝ) = (y' : ℝ) := by linarith [hyy]
      exact h (by exact_mod_cast hyeq)
    -- ω ^ 2^b = 1
    have hωpow : ω ^ (2 ^ b) = 1 := by
      have hstep : ω ^ (2 ^ b)
          = Complex.exp ((((y : ℤ) - (y' : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
        rw [hω, ← Complex.exp_nat_mul]
        congr 1
        have h2b : ((2 : ℂ)) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
        push_cast
        field_simp
      rw [hstep, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hωne, hωpow, sub_self, zero_div]

/-- **★★ QFT Parseval / completeness (UNNORMALIZED kernel ⇒ factor `2^b`).**
    `∑_{k<2^b} ‖∑_{y<2^b} C y · qftKernel b y k‖² = 2^b · ∑_{y<2^b} ‖C y‖²`. -/
theorem qft_parseval (b : ℕ) (C : ℕ → ℂ) :
    (∑ k ∈ Finset.range (2 ^ b), Complex.normSq (∑ y ∈ Finset.range (2 ^ b), C y * qftKernel b y k))
      = 2 ^ b * ∑ y ∈ Finset.range (2 ^ b), Complex.normSq (C y) := by
  have hexpand : ∀ k, (∑ y ∈ Finset.range (2 ^ b), C y * qftKernel b y k)
        * (starRingEnd ℂ) (∑ y ∈ Finset.range (2 ^ b), C y * qftKernel b y k)
      = ∑ y ∈ Finset.range (2 ^ b), ∑ y' ∈ Finset.range (2 ^ b),
          (C y * (starRingEnd ℂ) (C y')) * (qftKernel b y k * (starRingEnd ℂ) (qftKernel b y' k)) := by
    intro k
    rw [map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => by rw [map_mul]; ring))
  have key :
      (↑(∑ k ∈ Finset.range (2 ^ b), Complex.normSq (∑ y ∈ Finset.range (2 ^ b), C y * qftKernel b y k)) : ℂ)
      = ↑(2 ^ b * ∑ y ∈ Finset.range (2 ^ b), Complex.normSq (C y)) := by
    push_cast
    rw [Finset.sum_congr rfl (fun k _ => (Complex.mul_conj _).symm),
        Finset.sum_congr rfl (fun k _ => hexpand k), Finset.sum_comm,
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun y' hy' => by
      rw [← Finset.mul_sum,
          qftKernel_orthogonality b y y' (Finset.mem_range.mp hy) (Finset.mem_range.mp hy')]))]
    rw [Finset.sum_congr rfl (fun y hy => by
      rw [Finset.sum_eq_single_of_mem y hy
            (fun y' _ hne => by rw [if_neg (fun h => hne h.symm), mul_zero]), if_pos rfl])]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by rw [Complex.mul_conj]; ring)
  exact_mod_cast key

end FormalRV.QFT.TwoRegisterQFT
