/-
  FormalRV.Shor.CFS.EHIdealEkeraLemma1Tail — the ANALYTIC core of Ekerå-2023 (arXiv:2309.01754) Lemma 1
  (cont-83): the pointwise Dirichlet/geometric-series UPPER bound on the Ekerå–Håstad Lemma-7 phase kernel
  `ehPlusLemma7Expr`, which is the "smallest non-wrapper analytic lemma from the paper" underlying the τ-good
  bad-mass tail bound `Lemma7TrigammaTail` (defined in `EHIdealEkera2023.lean`).

  Where `EkeraLemma7.lean` proves the LOWER bound (constructive interference: for a GOOD residue `|c|≤2^{m-2}`,
  every phase angle is `≤π/4` so `‖∑_b e^{iθ}‖² ≥ T_e²/2`), this file proves the complementary UPPER bound for a
  general nonzero residue `c` by the OPPOSITE mechanism: the per-`b` phases form a partial GEOMETRIC series over the
  contiguous `b`-interval `ehBePlus e`, so `‖∑_b e^{iθ_b c}‖ ≤ 2/‖e^{iA}−1‖` (`A = (2π/2^{ℓ+m})·c`), and Jordan's
  inequality (`Real.mul_abs_le_abs_sin`) gives `‖e^{iA}−1‖ = 2|sin(A/2)| ≥ 4|c|/2^{ℓ+m}`.  Combined with the
  `#e ≤ 2·2^{ℓ+m}` count this yields `ehPlusLemma7Expr ℓ m d c ≤ 2^{m−ℓ−1}/c²`.

  No `sorry`/`admit`/`native_decide`/new axioms.  No parallel probability model — reuses `ehPlusLemma7Expr`,
  `ehEPlus`/`ehBePlus`, `ehEPlus_card_le`, and standard Mathlib (`geom_sum_Ico`,
  `Complex.norm_exp_I_mul_ofReal_sub_one`, `Real.mul_abs_le_abs_sin`).
-/
import FormalRV.Shor.CFS.EHIdealEkera2023
import FormalRV.QFT.TwoRegisterQFT.Parseval
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators
open EHPlusConvention (ehEPlus ehBePlus)
open FormalRV.QFT.TwoRegisterQFT (qftKernel qft2FiberAmp qft2MeasProb qft_parseval qftKernel_normSq_eq_one)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)

/-! ## §1. Trivial reusable facts about the Lemma-7 phase kernel. -/

/-- The Ekerå–Håstad Lemma-7 phase kernel is nonnegative (a nonneg scalar times a sum of `Complex.normSq`). -/
theorem ehPlusLemma7Expr_nonneg (ℓ m d : ℕ) (c : ℤ) : 0 ≤ ehPlusLemma7Expr ℓ m d c := by
  unfold ehPlusLemma7Expr
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ => Complex.normSq_nonneg _))

/-- A pure-phase unit vector has unit norm. -/
theorem norm_exp_ofReal_mul_I_eq_one (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

/-! ## §2. The abstract partial-geometric-series norm bound (Dirichlet kernel). -/

/-- **Dirichlet/geometric partial-sum norm bound.**  For a UNIT phasor `w` (`‖w‖=1`, `w≠1`) the partial geometric
    sum over any contiguous interval `[b0,b1)` has norm `≤ 2/‖w−1‖`.  (Closed form `geom_sum_Ico`, then
    `‖w^{b1}−w^{b0}‖ ≤ ‖w^{b1}‖+‖w^{b0}‖ = 2`.)  This is the source of the `1/c²` off-peak decay. -/
theorem geom_sum_Ico_norm_le (w : ℂ) (hw1 : ‖w‖ = 1) (hw : w ≠ 1) (b0 b1 : ℕ) (hb : b0 ≤ b1) :
    ‖∑ i ∈ Finset.Ico b0 b1, w ^ i‖ ≤ 2 / ‖w - 1‖ := by
  have hden : 0 < ‖w - 1‖ := by rw [norm_pos_iff, sub_ne_zero]; exact hw
  have hnum : ‖w ^ b1 - w ^ b0‖ ≤ 2 := by
    calc ‖w ^ b1 - w ^ b0‖ ≤ ‖w ^ b1‖ + ‖w ^ b0‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hw1, one_pow, one_pow]; norm_num
  rw [geom_sum_Ico hw hb, norm_div]
  gcongr

/-! ## §3. The phase factorization and the `sin` lower bound on `‖w−1‖`. -/

/-- **Phase factorization.**  The Lemma-7 summand `e^{i·(2π/2^{ℓ+m})·(b−2^{ℓ-1})·c}` factors as `w^b`
    (`w = e^{i·(2π/2^{ℓ+m})·c}`) times a `b`-independent unit constant — turning the `b`-sum into a geometric
    series. -/
theorem exp_theta_b_factor (ℓ m : ℕ) (c : ℤ) (b : ℕ) :
    Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ)
        * Complex.I)
      = Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * (c : ℝ)) : ℝ) * Complex.I) ^ b
        * Complex.exp ((-((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * (c : ℝ)) * (2 : ℝ) ^ (ℓ - 1) : ℝ)
            * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The `sin` lower bound on `‖w−1‖` (Jordan's inequality).**  For a nonzero balanced residue with
    `|c| ≤ 2^{ℓ+m-1}`, `‖e^{i·(2π/2^{ℓ+m})·c} − 1‖ = 2|sin(π c/2^{ℓ+m})| ≥ 4|c|/2^{ℓ+m}` (via
    `Real.mul_abs_le_abs_sin`).  This is the off-peak decay driver. -/
theorem w_sub_one_norm_ge (ℓ m : ℕ) (hℓm : 1 ≤ ℓ + m) (c : ℤ) (hclt : |c| ≤ 2 ^ (ℓ + m - 1)) :
    4 * |(c : ℝ)| / (2 : ℝ) ^ (ℓ + m)
      ≤ ‖Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * (c : ℝ)) : ℝ) * Complex.I) - 1‖ := by
  set P : ℝ := (2 : ℝ) ^ (ℓ + m) with hP
  have hPpos : 0 < P := by rw [hP]; positivity
  set A : ℝ := (2 * Real.pi / P) * (c : ℝ) with hA
  -- `‖w − 1‖ = 2|sin(A/2)|`
  have hnorm : ‖Complex.exp ((A : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin (A / 2)| := by
    rw [mul_comm ((A : ℝ) : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm]
  -- `|c| ≤ P/2` as reals
  have hcR : |(c : ℝ)| ≤ P / 2 := by
    have h1 : |(c : ℝ)| ≤ ((2 ^ (ℓ + m - 1) : ℕ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast hclt
    have h2 : ((2 ^ (ℓ + m - 1) : ℕ) : ℝ) = P / 2 := by
      rw [hP, show ℓ + m = (ℓ + m - 1) + 1 by omega, pow_succ]; push_cast; ring
    rw [h2] at h1; exact h1
  have hcnn : 0 ≤ |(c : ℝ)| := abs_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  -- `|A/2| = π|c|/P`
  have hAhalf_abs : |A / 2| = Real.pi * |(c : ℝ)| / P := by
    have hAeq : A / 2 = (Real.pi / P) * (c : ℝ) := by rw [hA]; ring
    rw [hAeq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / P)]
    ring
  -- `|A/2| ≤ π/2`
  have hxle : |A / 2| ≤ Real.pi / 2 := by
    rw [hAhalf_abs, div_le_iff₀ hPpos]
    nlinarith [mul_le_mul_of_nonneg_left hcR hpi.le]
  -- Jordan: `2/π · |A/2| ≤ |sin(A/2)|`
  have hjordan := Real.mul_abs_le_abs_sin hxle
  rw [hAhalf_abs] at hjordan
  -- `2/π · (π|c|/P) = 2|c|/P`
  have heq : 2 / Real.pi * (Real.pi * |(c : ℝ)| / P) = 2 * |(c : ℝ)| / P := by
    field_simp
  rw [heq] at hjordan
  -- conclude `4|c|/P ≤ 2|sin(A/2)|`
  have hfac : 4 * |(c : ℝ)| / P = 2 * (2 * |(c : ℝ)| / P) := by ring
  rw [hfac]
  linarith [hjordan]

/-! ## §4. `ehBePlus e` is a contiguous `b`-interval (source: the valid-`b` predicate is monotone in `b`). -/

/-- For `d > 0`, the valid-`b` set `ehBePlus ℓ m d e` is a contiguous integer interval `Finset.Ico b0 b1`
    (the predicate `bd ≤ e ∧ e−2^{ℓ+m} < bd` is monotone in `b`).  This is what makes the `b`-sum a partial
    GEOMETRIC series. -/
theorem ehBePlus_eq_Ico (ℓ m d : ℕ) (hd : 0 < d) (e : ℤ) :
    ∃ b0 b1 : ℕ, b0 ≤ b1 ∧ ehBePlus ℓ m d e = Finset.Ico b0 b1 := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  unfold EHPlusConvention.ehBePlus
  set lo : ℤ := (e - (2 : ℤ) ^ (ℓ + m)) / (d : ℤ) with hlo
  set hi : ℤ := e / (d : ℤ) with hhi
  refine ⟨(lo + 1).toNat, max ((lo + 1).toNat) (min (2 ^ ℓ) (hi + 1).toNat), le_max_left _ _, ?_⟩
  ext b
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have hup : (b : ℤ) * (d : ℤ) ≤ e ↔ (b : ℤ) ≤ hi := by rw [hhi, Int.le_ediv_iff_mul_le hdZ]
  have hdn : (e - (2 : ℤ) ^ (ℓ + m)) < (b : ℤ) * (d : ℤ) ↔ lo < (b : ℤ) := by
    rw [hlo, Int.ediv_lt_iff_lt_mul hdZ]
  omega

/-! ## §5. The per-`e` geometric norm bound: `‖∑_b e^{iθ_b c}‖ ≤ 2^{ℓ+m-1}/|c|`. -/

/-- **★ The per-`e` off-peak norm bound.**  For a nonzero balanced residue with `|c| ≤ 2^{ℓ+m-1}`, the per-`e`
    `b`-sum is a partial geometric series with unit ratio `w = e^{i·(2π/2^{ℓ+m})·c}`, so its norm is
    `≤ 2/‖w−1‖ ≤ 2^{ℓ+m-1}/|c|` (geometric bound + Jordan).  Uniform in `e`. -/
theorem ehLemma7_bSum_norm_le (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hd : 0 < d) (c : ℤ)
    (hc0 : c ≠ 0) (hclt : |c| ≤ 2 ^ (ℓ + m - 1)) (e : ℤ) :
    ‖∑ b ∈ ehBePlus ℓ m d e, Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
        * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I)‖
      ≤ (2 : ℝ) ^ (ℓ + m - 1) / |(c : ℝ)| := by
  set w : ℂ := Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * (c : ℝ)) : ℝ) * Complex.I) with hwdef
  set cst : ℂ := Complex.exp ((-((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * (c : ℝ)) * (2 : ℝ) ^ (ℓ - 1) : ℝ)
      * Complex.I) with hcstdef
  have hsum_eq : (∑ b ∈ ehBePlus ℓ m d e, Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
        * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I))
      = (∑ b ∈ ehBePlus ℓ m d e, w ^ b) * cst := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => exp_theta_b_factor ℓ m c b)
  rw [hsum_eq, norm_mul, hcstdef, norm_exp_ofReal_mul_I_eq_one, mul_one]
  obtain ⟨b0, b1, hb01, hIco⟩ := ehBePlus_eq_Ico ℓ m d hd e
  rw [hIco]
  have hwnorm : ‖w‖ = 1 := by rw [hwdef]; exact norm_exp_ofReal_mul_I_eq_one _
  have hwsub : 4 * |(c : ℝ)| / (2 : ℝ) ^ (ℓ + m) ≤ ‖w - 1‖ := by
    rw [hwdef]; exact w_sub_one_norm_ge ℓ m (by omega) c hclt
  have hcpos : 0 < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc0)
  have hBpos : 0 < 4 * |(c : ℝ)| / (2 : ℝ) ^ (ℓ + m) :=
    div_pos (mul_pos (by norm_num) hcpos) (by positivity)
  have hden_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le hBpos hwsub
  have hwne : w ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hden_pos; exact lt_irrefl 0 hden_pos
  refine le_trans (geom_sum_Ico_norm_le w hwnorm hwne b0 b1 hb01) ?_
  have hstep : (2 : ℝ) / ‖w - 1‖ ≤ 2 / (4 * |(c : ℝ)| / (2 : ℝ) ^ (ℓ + m)) :=
    div_le_div_of_nonneg_left (by norm_num) hBpos hwsub
  refine le_trans hstep (le_of_eq ?_)
  rw [div_div_eq_mul_div]
  have hP2 : (2 : ℝ) ^ (ℓ + m) = 2 * (2 : ℝ) ^ (ℓ + m - 1) := by
    conv_lhs => rw [show ℓ + m = (ℓ + m - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hP2]; field_simp; ring

/-! ## §6. THE pointwise inverse-square kernel bound (Ekerå-2023 Lemma-1 off-peak decay). -/

/-- **★★ THE POINTWISE OFF-PEAK BOUND (the paper's Lemma-1 analytic inequality).**  For short-DLP parameters
    (`ℓ ≥ 1`, `0 < d < 2^m`) and a nonzero balanced residue `c` with `|c| ≤ 2^{ℓ+m-1}`, the Ekerå–Håstad Lemma-7
    phase kernel decays as `ehPlusLemma7Expr ℓ m d c ≤ 2^m / (2^{ℓ+1}·c²) = 2^{m−ℓ−1}/c²`.  This is the honest,
    conjecture-free analytic core of the τ-good tail bound: the geometric-series (`ehLemma7_bSum_norm_le`) per-`e`
    bound, summed over `≤ 2·2^{ℓ+m}` values of `e` (`ehEPlus_card_le`), against the `1/2^{2(2ℓ+m)}` prefactor. -/
theorem lemma7_bad_residue_le_inverse_square (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hdlt : d < 2 ^ m)
    (c : ℤ) (hc0 : c ≠ 0) (hclt : |c| ≤ 2 ^ (ℓ + m - 1)) :
    ehPlusLemma7Expr ℓ m d c ≤ (2 : ℝ) ^ m / ((2 : ℝ) ^ (ℓ + 1) * (c : ℝ) ^ 2) := by
  have hc0R : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hBnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 / (c : ℝ) ^ 2 := by positivity
  -- per-`e` `normSq` bound
  have hperE : ∀ e ∈ ehEPlus ℓ m d, Complex.normSq (∑ b ∈ ehBePlus ℓ m d e,
      Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ)
        * Complex.I))
      ≤ ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 / (c : ℝ) ^ 2 := by
    intro e _
    have hb := ehLemma7_bSum_norm_le ℓ m d hℓ hd c hc0 hclt e
    calc Complex.normSq (∑ b ∈ ehBePlus ℓ m d e, Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
            * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I))
        = ‖∑ b ∈ ehBePlus ℓ m d e, Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
            * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I)‖ ^ 2 :=
          Complex.normSq_eq_norm_sq _
      _ ≤ ((2 : ℝ) ^ (ℓ + m - 1) / |(c : ℝ)|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 / (c : ℝ) ^ 2 := by rw [div_pow, sq_abs]
  -- coefficient identity `2^{m−ℓ−1}`
  have hCoef : (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * (2 * (2 : ℝ) ^ (ℓ + m)) * ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2
      = (2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1) := by
    have hlone : (2 : ℝ) * (2 : ℝ) ^ (ℓ + m) = (2 : ℝ) ^ (ℓ + m + 1) := by rw [pow_succ]; ring
    have hsq : ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 = (2 : ℝ) ^ (2 * (ℓ + m - 1)) := by rw [← pow_mul]; ring_nf
    rw [hlone, hsq, mul_assoc, ← pow_add, one_div, inv_mul_eq_div,
        div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
    congr 1
    omega
  -- assemble
  have hmid : ∑ e ∈ ehEPlus ℓ m d, Complex.normSq (∑ b ∈ ehBePlus ℓ m d e,
      Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ)
        * Complex.I))
      ≤ (2 * (2 : ℝ) ^ (ℓ + m)) * (((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 / (c : ℝ) ^ 2) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ hperE) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (EHPlusConvention.ehEPlus_card_le ℓ m d hdlt) hBnn
  unfold ehPlusLemma7Expr
  refine le_trans (mul_le_mul_of_nonneg_left hmid (by positivity)) (le_of_eq ?_)
  rw [show (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
          * ((2 * (2 : ℝ) ^ (ℓ + m)) * (((2 : ℝ) ^ (ℓ + m - 1)) ^ 2 / (c : ℝ) ^ 2))
        = ((1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * (2 * (2 : ℝ) ^ (ℓ + m)) * ((2 : ℝ) ^ (ℓ + m - 1)) ^ 2)
            / (c : ℝ) ^ 2 from by ring, hCoef, div_div]

/-! ## §7. The τ-bad mass reduced to an EXPLICIT rational `1/c²` tail sum (P2 bad-`k` reindex). -/

/-- A balanced residue mod `2^n` has magnitude `≤ 2^{n-1}` (`Int.bmod` lives in `[-2^{n-1}, 2^{n-1})`).  So EVERY
    `c_{j,k}` automatically satisfies the pointwise bound's range hypothesis. -/
theorem bmod_abs_le_half (n : ℕ) (x : ℤ) (hn : 1 ≤ n) : |Int.bmod x (2 ^ n)| ≤ (2 : ℤ) ^ (n - 1) := by
  have h0 : 0 < (2 ^ n : ℕ) := by positivity
  have hle := Int.bmod_le (x := x) (m := 2 ^ n) h0
  have hge := Int.le_bmod (x := x) (m := 2 ^ n) h0
  have hcast : ((2 ^ n : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (n - 1) := by
    push_cast
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hcast] at hle hge
  rw [abs_le]
  omega

/-- **★ τ-BAD MASS ≤ EXPLICIT RATIONAL TAIL (P2 bad-`k` reindex).**  Applying the pointwise off-peak bound
    `lemma7_bad_residue_le_inverse_square` to each NON-τ-good `k` (whose residue `c_{j,k}` is nonzero — indeed
    `|c_{j,k}| > 2^{m+τ}` — and automatically satisfies `|c| ≤ 2^{ℓ+m-1}` since it is a balanced residue), the τ-bad
    mass is bounded by an EXPLICIT sum of `2^m/(2^{ℓ+1}·c_{j,k}²)`.  This eliminates the phase kernel entirely: the
    ONLY remaining obligation for `Lemma7TrigammaTail` is now the pure arithmetic Gauss-sum tail
    `∑_{k:¬τ-good} 2^m/(2^{ℓ+1}·c_{j,k}²) ≤ trigamma(2^τ)·(∑_k ehPlusLemma7Expr(c_{j,k}))` — a `1/c²` tail over the
    `2^m`-grid of residues with `|c| > 2^{m+τ}`, versus the peak denominator (no phase integrals left). -/
theorem badTauMassPlus_le_inverse_square_tail (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hdlt : d < 2 ^ m)
    (τ j : ℕ) :
    badTauMassPlus ℓ m d τ j
      ≤ ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then 0
          else (2 : ℝ) ^ m / ((2 : ℝ) ^ (ℓ + 1)
            * ((Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m)) : ℤ) : ℝ) ^ 2) := by
  rw [badTauMassPlus_eq_lemma7_tail]
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs with hgood
  · exact le_refl 0
  · set c := Int.bmod ((2 : ℤ) ^ m * (k.val : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m)) with hc
    have hcpos : (2 : ℤ) ^ (m + τ) < |c| := by rw [hc]; exact not_le.mp hgood
    have hc0 : c ≠ 0 := by
      intro hzero; rw [hzero, abs_zero] at hcpos; exact absurd hcpos (not_lt.mpr (by positivity))
    have hclt : |c| ≤ (2 : ℤ) ^ (ℓ + m - 1) := by
      rw [hc]; exact bmod_abs_le_half (ℓ + m) _ (by omega)
    exact lemma7_bad_residue_le_inverse_square ℓ m d hℓ hd hdlt c hc0 hclt

/-! ## §8. Pillar B core: the abstract inverse-square coset tail (→ `trigamma(2^τ)/2^{2m}`). -/

open FormalRV.CFS.Trigamma (trigamma trigamma_summable)

/-- **Abstract inverse-square coset tail.**  A finite set `T` of integers, each `> 2^{m+τ}` and pairwise
    congruent modulo `2^m`, satisfies `∑_{c∈T} 1/c² ≤ trigamma(2^τ)/2^{2m}`.  Proof: `c ↦ (c/2^m − 2^τ)` is a
    nonneg-valued INJECTION on `T` (equal residues mod `2^m` + distinctness ⇒ distinct floors), with
    `c ≥ 2^m·(2^τ + (c/2^m − 2^τ))`, so `1/c² ≤ 1/(2^{2m}(2^τ+n)²)`; the injective image sum is `≤` the full
    `trigamma(2^τ)` tail (`Finset.sum_le_tsum`). -/
theorem invSq_sum_le_trigamma (m τ : ℕ) (T : Finset ℤ)
    (hpos : ∀ c ∈ T, (2 : ℤ) ^ (m + τ) < c)
    (hres : ∀ c ∈ T, ∀ c' ∈ T, (2 : ℤ) ^ m ∣ (c - c')) :
    ∑ c ∈ T, 1 / ((c : ℝ)) ^ 2 ≤ trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by
  have h2m : (0 : ℤ) < 2 ^ m := by positivity
  set g : ℤ → ℕ := fun c => (c / 2 ^ m - 2 ^ τ).toNat with hg
  have hfloor_ge : ∀ c ∈ T, (2 : ℤ) ^ τ ≤ c / 2 ^ m := by
    intro c hc
    rw [Int.le_ediv_iff_mul_le h2m, ← pow_add, show τ + m = m + τ from Nat.add_comm τ m]
    exact le_of_lt (hpos c hc)
  have hgc : ∀ c ∈ T, ((g c : ℕ) : ℤ) = c / 2 ^ m - 2 ^ τ := by
    intro c hc; rw [hg]; exact Int.toNat_of_nonneg (by linarith [hfloor_ge c hc])
  have hc_ge : ∀ c ∈ T, (2 : ℤ) ^ m * ((2 : ℤ) ^ τ + (g c : ℕ)) ≤ c := by
    intro c hc
    rw [hgc c hc, show (2 : ℤ) ^ m * ((2 : ℤ) ^ τ + (c / 2 ^ m - 2 ^ τ)) = 2 ^ m * (c / 2 ^ m) by ring]
    have h1 := Int.mul_ediv_add_emod c (2 ^ m)
    have h2 := Int.emod_nonneg c (ne_of_gt h2m)
    linarith
  have hinj : ∀ c ∈ T, ∀ c' ∈ T, g c = g c' → c = c' := by
    intro c hc c' hc' heq
    have e1 : c / 2 ^ m = c' / 2 ^ m := by
      have a1 := hgc c hc; have a2 := hgc c' hc'
      have hh : ((g c : ℕ) : ℤ) = ((g c' : ℕ) : ℤ) := by exact_mod_cast heq
      rw [a1, a2] at hh; linarith
    have emeq : c % 2 ^ m = c' % 2 ^ m := (Int.modEq_iff_dvd.mpr (hres c hc c' hc')).symm
    calc c = 2 ^ m * (c / 2 ^ m) + c % 2 ^ m := (Int.mul_ediv_add_emod c (2 ^ m)).symm
      _ = 2 ^ m * (c' / 2 ^ m) + c' % 2 ^ m := by rw [e1, emeq]
      _ = c' := Int.mul_ediv_add_emod c' (2 ^ m)
  have hcong : ∀ n : ℕ, (1 / (2 : ℝ) ^ (2 * m)) * (1 / ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2)
      = 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2) := by
    intro n; rw [div_mul_div_comm, one_mul]
  have hbound : ∀ c ∈ T,
      1 / ((c : ℝ)) ^ 2 ≤ 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (g c : ℕ)) ^ 2) := by
    intro c hc
    have hcZ : (0 : ℤ) < c := lt_trans (by positivity) (hpos c hc)
    have hden : (0 : ℝ) < (2 : ℝ) ^ m * ((2 : ℝ) ^ τ + (g c : ℕ)) := by positivity
    have hcgeR : (2 : ℝ) ^ m * ((2 : ℝ) ^ τ + (g c : ℕ)) ≤ (c : ℝ) := by
      have hz := hc_ge c hc
      have : ((2 : ℤ) ^ m * ((2 : ℤ) ^ τ + (g c : ℕ)) : ℝ) ≤ ((c : ℤ) : ℝ) := by exact_mod_cast hz
      push_cast at this ⊢; linarith
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (g c : ℕ)) ^ 2
        = ((2 : ℝ) ^ m * ((2 : ℝ) ^ τ + (g c : ℕ))) ^ 2 := by
          rw [show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul, ← mul_pow]
      _ ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hden) hcgeR 2
  have hsummable : Summable (fun n : ℕ => 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2)) := by
    have hbase := (trigamma_summable ((2 : ℝ) ^ τ) (by positivity)).mul_left (1 / (2 : ℝ) ^ (2 * m))
    exact hbase.congr (fun n => hcong n)
  calc ∑ c ∈ T, 1 / ((c : ℝ)) ^ 2
      ≤ ∑ c ∈ T, 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (g c : ℕ)) ^ 2) := Finset.sum_le_sum hbound
    _ = ∑ n ∈ T.image g, 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑' n : ℕ, 1 / ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2) :=
        Summable.sum_le_tsum _ (fun n _ => by positivity) hsummable
    _ = trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by
        rw [show trigamma ((2 : ℝ) ^ τ) = ∑' n : ℕ, 1 / ((2 : ℝ) ^ τ + (n : ℝ)) ^ 2 from rfl,
            ← tsum_congr hcong, tsum_mul_left, one_div_mul_eq_div]

/-! ## §9. Grid/coset facts for `c(k) = bmod(2^m·k − d·j, 2^(ℓ+m))` (no gcd/oddness on `d`). -/

/-- **Injectivity of the residue map on `Fin (2^ℓ)`** (NO assumption on `d`).  `k ↦ bmod(2^m·k − d·j)` is
    injective: equal residues ⇒ `2^(ℓ+m) ∣ 2^m·(k−k')` ⇒ `2^ℓ ∣ (k−k')` ⇒ `k = k'` (as `|k−k'| < 2^ℓ`). -/
theorem bmod_coset_inj (ℓ m d j : ℕ) (k k' : Fin (2 ^ ℓ))
    (heq : Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m))
         = Int.bmod (2 ^ m * (k'.val : ℤ) - d * j) (2 ^ (ℓ + m))) :
    k = k' := by
  have hcong : (2 ^ m * (k.val : ℤ) - d * j) ≡ (2 ^ m * (k'.val : ℤ) - d * j) [ZMOD (2 ^ (ℓ + m) : ℕ)] := by
    unfold Int.ModEq
    rw [← Int.bmod_emod (x := 2 ^ m * (k.val : ℤ) - d * j),
        ← Int.bmod_emod (x := 2 ^ m * (k'.val : ℤ) - d * j), heq]
  have hdvd : ((2 ^ (ℓ + m) : ℕ) : ℤ) ∣ (2 ^ m * (k'.val : ℤ) - 2 ^ m * (k.val : ℤ)) := by
    have h := hcong.dvd
    have he : (2 ^ m * (k'.val : ℤ) - (d : ℤ) * j) - (2 ^ m * (k.val : ℤ) - (d : ℤ) * j)
        = 2 ^ m * (k'.val : ℤ) - 2 ^ m * (k.val : ℤ) := by ring
    rwa [he] at h
  have hfac : ((2 ^ (ℓ + m) : ℕ) : ℤ) = 2 ^ m * ((2 ^ ℓ : ℕ) : ℤ) := by
    rw [Nat.add_comm ℓ m, pow_add]; push_cast; ring
  have hdvd2 : ((2 ^ ℓ : ℕ) : ℤ) ∣ ((k'.val : ℤ) - (k.val : ℤ)) := by
    rw [hfac, show (2 : ℤ) ^ m * (k'.val : ℤ) - 2 ^ m * (k.val : ℤ)
          = 2 ^ m * ((k'.val : ℤ) - k.val) by ring] at hdvd
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ m ≠ 0)).mp hdvd
  have hlt : |(k'.val : ℤ) - k.val| < ((2 ^ ℓ : ℕ) : ℤ) := by
    have h1 : (k.val : ℤ) < ((2 ^ ℓ : ℕ) : ℤ) := by exact_mod_cast k.isLt
    have h2 : (k'.val : ℤ) < ((2 ^ ℓ : ℕ) : ℤ) := by exact_mod_cast k'.isLt
    have h0 : (0 : ℤ) ≤ (k.val : ℤ) := by positivity
    have h0' : (0 : ℤ) ≤ (k'.val : ℤ) := by positivity
    rw [abs_lt]; omega
  have hk0 : (k'.val : ℤ) - k.val = 0 := by
    by_contra hne
    exact absurd hlt (not_lt.mpr (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd2)))
  exact Fin.ext (by omega)

/-- **Common residue class (mod `2^m`)** (NO assumption on `d`).  All `c(k)` are `≡ −d·j (mod 2^m)`, so any two
    differ by a multiple of `2^m` — exactly the `invSq_sum_le_trigamma` hypothesis. -/
theorem bmod_coset_res (ℓ m d j : ℕ) (k k' : Fin (2 ^ ℓ)) :
    (2 : ℤ) ^ m ∣ (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m))
      - Int.bmod (2 ^ m * (k'.val : ℤ) - d * j) (2 ^ (ℓ + m))) := by
  have hpd : (2 : ℤ) ^ m ∣ ((2 ^ (ℓ + m) : ℕ) : ℤ) := by
    rw [show ((2 ^ (ℓ + m) : ℕ) : ℤ) = (2 : ℤ) ^ (ℓ + m) by push_cast; ring]
    exact pow_dvd_pow 2 (by omega)
  have key : ∀ k'' : Fin (2 ^ ℓ),
      Int.bmod (2 ^ m * (k''.val : ℤ) - d * j) (2 ^ (ℓ + m)) ≡ -((d : ℤ) * j) [ZMOD (2 : ℤ) ^ m] := by
    intro k''
    have hb : Int.bmod (2 ^ m * (k''.val : ℤ) - d * j) (2 ^ (ℓ + m))
        ≡ (2 ^ m * (k''.val : ℤ) - d * j) [ZMOD ((2 ^ (ℓ + m) : ℕ) : ℤ)] := by
      show _ % _ = _ % _; rw [Int.bmod_emod]
    refine (hb.of_dvd hpd).trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show (-((d : ℤ) * j)) - (2 ^ m * (k''.val : ℤ) - d * j) = -(2 ^ m * (k''.val : ℤ)) by ring]
    exact (dvd_neg).mpr (dvd_mul_right _ _)
  exact ((key k').trans (key k).symm).dvd

/-! ## §10. Pillar B, final shape: the τ-bad coset inverse-square tail. -/

/-- **★ The coset inverse-square tail.**  Summing `1/c(k)²` over the NON-τ-good `k` (residues with `|c(k)| >
    2^{m+τ}`, congruent mod `2^m`), split by sign and mapped into `ℤ`, each side is bounded by the abstract
    `invSq_sum_le_trigamma` — so the total is `≤ 2·trigamma(2^τ)/2^{2m}`. -/
theorem cosetInvSqTail_le (ℓ m d τ j : ℕ) :
    ∑ k : Fin (2 ^ ℓ), (if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
      else 1 / (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2)
    ≤ 2 * trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by
  set c : Fin (2 ^ ℓ) → ℤ := fun k => Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) with hc
  set badF : Finset (Fin (2 ^ ℓ)) :=
    Finset.univ.filter (fun k => ¬ IdealTauGoodPairPlus ℓ m d τ j k.val) with hbadF
  have hbadlt : ∀ k ∈ badF, (2 : ℤ) ^ (m + τ) < |c k| := by
    intro k hk; exact not_le.mp (Finset.mem_filter.mp hk).2
  -- LHS = ∑_{badF} 1/c²
  have hLHS : (∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
      else 1 / (c k : ℝ) ^ 2) = ∑ k ∈ badF, 1 / (c k : ℝ) ^ 2 := by
    rw [hbadF, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun k _ => by by_cases h : IdealTauGoodPairPlus ℓ m d τ j k.val <;> simp [h])
  rw [hLHS]
  -- split by sign
  have hsplit := Finset.sum_filter_add_sum_filter_not badF (fun k => 0 < c k) (fun k => 1 / (c k : ℝ) ^ 2)
  rw [← hsplit]
  -- positive side
  have hpos_le : ∑ k ∈ badF.filter (fun k => 0 < c k), 1 / (c k : ℝ) ^ 2
      ≤ trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by
    have hinj : ∀ x ∈ badF.filter (fun k => 0 < c k), ∀ y ∈ badF.filter (fun k => 0 < c k),
        c x = c y → x = y := fun x _ y _ h => bmod_coset_inj ℓ m d j x y h
    rw [show ∑ k ∈ badF.filter (fun k => 0 < c k), 1 / (c k : ℝ) ^ 2
          = ∑ x ∈ (badF.filter (fun k => 0 < c k)).image c, 1 / (x : ℝ) ^ 2
        from (Finset.sum_image (f := fun x : ℤ => 1 / (x : ℝ) ^ 2) hinj).symm]
    refine invSq_sum_le_trigamma m τ _ ?_ ?_
    · intro cc hcc
      rw [Finset.mem_image] at hcc; obtain ⟨k, hk, rfl⟩ := hcc
      have h1 := hbadlt k (Finset.mem_filter.mp hk).1
      have h2 : 0 < c k := (Finset.mem_filter.mp hk).2
      rwa [abs_of_pos h2] at h1
    · intro cc hcc cc' hcc'
      rw [Finset.mem_image] at hcc hcc'
      obtain ⟨k, _, rfl⟩ := hcc; obtain ⟨k', _, rfl⟩ := hcc'
      exact bmod_coset_res ℓ m d j k k'
  -- negative side
  have hneg_le : ∑ k ∈ badF.filter (fun k => ¬ 0 < c k), 1 / (c k : ℝ) ^ 2
      ≤ trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by
    have hrw : ∑ k ∈ badF.filter (fun k => ¬ 0 < c k), 1 / (c k : ℝ) ^ 2
        = ∑ k ∈ badF.filter (fun k => ¬ 0 < c k), 1 / ((-(c k) : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by rw [show ((c k : ℤ) : ℝ) ^ 2 = ((-(c k) : ℤ) : ℝ) ^ 2 by
        push_cast; ring])
    rw [hrw]
    have hinj : ∀ x ∈ badF.filter (fun k => ¬ 0 < c k), ∀ y ∈ badF.filter (fun k => ¬ 0 < c k),
        (-(c x)) = (-(c y)) → x = y := fun x _ y _ h => bmod_coset_inj ℓ m d j x y (by linarith [neg_inj.mp h])
    rw [show ∑ k ∈ badF.filter (fun k => ¬ 0 < c k), 1 / ((-(c k) : ℤ) : ℝ) ^ 2
          = ∑ x ∈ (badF.filter (fun k => ¬ 0 < c k)).image (fun k => -(c k)), 1 / (x : ℝ) ^ 2
        from (Finset.sum_image (f := fun x : ℤ => 1 / (x : ℝ) ^ 2) hinj).symm]
    refine invSq_sum_le_trigamma m τ _ ?_ ?_
    · intro cc hcc
      rw [Finset.mem_image] at hcc; obtain ⟨k, hk, rfl⟩ := hcc
      have h1 := hbadlt k (Finset.mem_filter.mp hk).1
      have h2 : c k ≤ 0 := not_lt.mp (Finset.mem_filter.mp hk).2
      have h3 : c k < 0 := by
        rcases lt_or_eq_of_le h2 with h | h
        · exact h
        · exfalso; rw [h, abs_zero] at h1; exact absurd h1 (not_lt.mpr (by positivity))
      rwa [abs_of_neg h3] at h1
    · intro cc hcc cc' hcc'
      rw [Finset.mem_image] at hcc hcc'
      obtain ⟨k, _, rfl⟩ := hcc; obtain ⟨k', _, rfl⟩ := hcc'
      have := bmod_coset_res ℓ m d j k k'
      rw [show (-(c k)) - (-(c k')) = -(c k - c k') by ring]
      exact (dvd_neg).mpr this
  have : (2 : ℝ) * trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m)
      = trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) + trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m) := by ring
  rw [this]
  exact add_le_add hpos_le hneg_le

/-- **★★ Pillar B (final shape).**  The τ-bad RATIONAL tail (the RHS of `badTauMassPlus_le_inverse_square_tail`)
    is `≤ trigamma(2^τ)/2^{ℓ+m}` — factor out `2^m/2^{ℓ+1}` and apply `cosetInvSqTail_le`. -/
theorem lemma7RationalTail_le (ℓ m d τ j : ℕ) :
    ∑ k : Fin (2 ^ ℓ), (if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
      else (2 : ℝ) ^ m / ((2 : ℝ) ^ (ℓ + 1)
        * (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2))
    ≤ trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (ℓ + m) := by
  have hfactor : (∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
        else (2 : ℝ) ^ m / ((2 : ℝ) ^ (ℓ + 1)
          * (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2))
      = ((2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1)) * ∑ k : Fin (2 ^ ℓ),
          (if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
            else 1 / (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : IdealTauGoodPairPlus ℓ m d τ j k.val
    · rw [if_pos h, if_pos h, mul_zero]
    · rw [if_neg h, if_neg h, div_mul_div_comm, mul_one]
  rw [hfactor]
  have hpow : (2 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (ℓ + 1 + 2 * m) = 1 / (2 : ℝ) ^ (ℓ + m) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega
  calc ((2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1)) * ∑ k : Fin (2 ^ ℓ),
          (if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
            else 1 / (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2)
      ≤ ((2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1)) * (2 * trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left (cosetInvSqTail_le ℓ m d τ j) (by positivity)
    _ = trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (ℓ + m) := by
        rw [show (2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1) * (2 * trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (2 * m))
              = trigamma ((2 : ℝ) ^ τ) * ((2 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (ℓ + 1 + 2 * m)) from by
              rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 from by rw [pow_succ],
                  show (2 : ℝ) ^ (ℓ + 1 + 2 * m) = (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (2 * m) from by
                    rw [pow_add]]; ring,
            hpow, mul_one_div]

/-- **★★★ τ-good Lemma 1's tail, CLOSED modulo the exact marginal (Pillar A).**  Given the exact uniform
    first-register marginal `∑_k ehPlusLemma7Expr(c_k) = 1/2^{ℓ+m}` (Pillar A), the paper-faithful
    `Lemma7TrigammaTail` holds — composing `badTauMassPlus_eq_lemma7_tail` (LHS = τ-bad mass),
    `badTauMassPlus_le_inverse_square_tail` (≤ rational tail), and `lemma7RationalTail_le` (Pillar B). -/
theorem Lemma7TrigammaTail_of_marginal (ℓ m d τ j : ℕ) (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hdlt : d < 2 ^ m)
    (hmarg : (∑ k : Fin (2 ^ ℓ), ehPlusLemma7Expr ℓ m d
        (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)))) = 1 / (2 : ℝ) ^ (ℓ + m)) :
    Lemma7TrigammaTail ℓ m d τ j := by
  unfold Lemma7TrigammaTail
  rw [hmarg]
  calc (∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
          else ehPlusLemma7Expr ℓ m d (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m))))
      = badTauMassPlus ℓ m d τ j := (badTauMassPlus_eq_lemma7_tail ℓ m d τ j).symm
    _ ≤ ∑ k : Fin (2 ^ ℓ), if IdealTauGoodPairPlus ℓ m d τ j k.val then (0 : ℝ)
          else (2 : ℝ) ^ m / ((2 : ℝ) ^ (ℓ + 1)
            * (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)) : ℝ) ^ 2) :=
        badTauMassPlus_le_inverse_square_tail ℓ m d hℓ hd hdlt τ j
    _ ≤ trigamma ((2 : ℝ) ^ τ) / (2 : ℝ) ^ (ℓ + m) := lemma7RationalTail_le ℓ m d τ j
    _ = trigamma ((2 : ℝ) ^ τ) * (1 / (2 : ℝ) ^ (ℓ + m)) := by rw [mul_one_div]

/-! ## §11. Pillar A: the exact uniform first-register marginal (via `qft_parseval`, on the Born object). -/

/-- **★ Per-`e` `k`-Parseval on the Born fibre.**  For each output value `e`, the second-register sum of the
    fibre Born weight is `(1/2^{2(2ℓ+m)})·2^ℓ·(ehBePlus e).card` — reindex the `(x,y)`-fibre to `ehBePlus e`
    (`ehFiber_reindexPlus`, collapsing `x`), factor the constant `ehInput`, and apply `qft_parseval` over `k`
    (`|qftKernel|=1` on the first register makes the `j`-dependence drop, hence uniformity). -/
theorem ehFiberAmp_kSum (ℓ m d j : ℕ) (e : ℤ) :
    (∑ k ∈ Finset.range (2 ^ ℓ),
        Complex.normSq (qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e))
      = (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * (2 : ℝ) ^ ℓ * ((ehBePlus ℓ m d e).card : ℝ) := by
  have hsub : ehBePlus ℓ m d e ⊆ Finset.range (2 ^ ℓ) := by
    unfold EHPlusConvention.ehBePlus; exact Finset.filter_subset _ _
  set Cb : ℕ → ℂ := fun b =>
    if b ∈ ehBePlus ℓ m d e then qftKernel (ℓ + m) (e - (b : ℤ) * (d : ℤ)).toNat j else 0 with hCb
  -- (A) the fibre amplitude factors as `pref · ∑_{b<2^ℓ} Cb · qftKernel ℓ b k`
  have hA : ∀ k, qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e
      = ((1 / (Real.sqrt ((2 : ℝ) ^ (ℓ + m) * (2 : ℝ) ^ ℓ) : ℂ))
          * (1 / (Real.sqrt ((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)))
        * ∑ b ∈ Finset.range (2 ^ ℓ), Cb b * qftKernel ℓ b k := by
    intro k
    unfold qft2FiberAmp
    rw [ehFiber_reindexPlus ℓ m d e
          (fun x y => ehInput ℓ m x y * qftKernel (ℓ + m) x j * qftKernel ℓ y k), mul_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_subset hsub
          (fun b _ hnot => by simp only [hCb, if_neg hnot, zero_mul, mul_zero])]
    exact Finset.sum_congr rfl (fun b hb => by
      simp only [hCb, if_pos hb]; unfold ehInput; ring)
  -- (B) ∑_{b<2^ℓ} normSq(Cb) = card
  have hB : (∑ b ∈ Finset.range (2 ^ ℓ), Complex.normSq (Cb b)) = ((ehBePlus ℓ m d e).card : ℝ) := by
    rw [← Finset.sum_subset hsub
          (fun b _ hnot => by simp only [hCb, if_neg hnot, Complex.normSq_zero])]
    have hone : ∀ b ∈ ehBePlus ℓ m d e, Complex.normSq (Cb b) = 1 :=
      fun b hb => by simp only [hCb, if_pos hb, qftKernel_normSq_eq_one]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- (C) the prefactor squared
  have hnA : Complex.normSq (1 / (Real.sqrt ((2 : ℝ) ^ (ℓ + m) * (2 : ℝ) ^ ℓ) : ℂ))
      = ((2 : ℝ) ^ (ℓ + m) * (2 : ℝ) ^ ℓ)⁻¹ := by
    rw [one_div, Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  have hnB : Complex.normSq (1 / (Real.sqrt ((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) = ((2 : ℝ) ^ (2 * ℓ + m))⁻¹ := by
    rw [one_div, Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  have hpref : Complex.normSq ((1 / (Real.sqrt ((2 : ℝ) ^ (ℓ + m) * (2 : ℝ) ^ ℓ) : ℂ))
      * (1 / (Real.sqrt ((2 : ℝ) ^ (2 * ℓ + m)) : ℂ))) = 1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)) := by
    rw [Complex.normSq_mul, hnA, hnB,
        show ((2 : ℝ) ^ (ℓ + m) * (2 : ℝ) ^ ℓ) = (2 : ℝ) ^ (2 * ℓ + m) from by
          rw [← pow_add]; congr 1; ring,
        show (2 : ℝ) ^ (2 * (2 * ℓ + m)) = (2 : ℝ) ^ (2 * ℓ + m) * (2 : ℝ) ^ (2 * ℓ + m) from by
          rw [← pow_add]; congr 1; ring]
    rw [← mul_inv, one_div]
  -- assemble
  rw [Finset.sum_congr rfl (fun k _ => by rw [hA k, Complex.normSq_mul]),
      ← Finset.mul_sum, qft_parseval ℓ Cb, hB, hpref]
  ring

/-- **★★★ EXACT UNIFORM FIRST-REGISTER MARGINAL (on the Born object).**  `∑_k ehCircuitMeasProbPlus ℓ m d j k
    = 1/2^{ℓ+m}` for every `j` — uniform, via `qft2MeasProb` normalization: swap `∑_k ∑_e`, apply the per-`e`
    `k`-Parseval (`ehFiberAmp_kSum`), and use the fibre count `∑_e (ehBePlus e).card = 2^{2ℓ+m}` (`ehTtotPlus`). -/
theorem ehCircuitMeasProbPlus_firstReg_marginal_uniform (ℓ m d j : ℕ) :
    (∑ k : Fin (2 ^ ℓ), ehCircuitMeasProbPlus ℓ m d j k.val) = 1 / (2 : ℝ) ^ (ℓ + m) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ehCircuitMeasProbPlus ℓ m d j k) (2 ^ ℓ)]
  have hunf : ∀ k, ehCircuitMeasProbPlus ℓ m d j k
      = ∑ e ∈ ehEPlus ℓ m d,
          Complex.normSq (qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e) := fun _ => rfl
  rw [Finset.sum_congr rfl (fun k _ => hunf k), Finset.sum_comm,
      Finset.sum_congr rfl (fun e _ => ehFiberAmp_kSum ℓ m d j e),
      ← Finset.mul_sum, EHPlusConvention.ehTtotPlus ℓ m d]
  have e1 : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ + m) = (2 : ℝ) ^ (3 * ℓ + m) := by rw [← pow_add]; congr 1; ring
  rw [mul_assoc, e1, div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity), one_mul,
      ← pow_add]
  congr 1; omega

/-- The ideal first-register marginal is exactly `1/2^{ℓ+m}` (definitional wrapper of the Born marginal). -/
theorem idealFirstRegMarginalPlus_eq (ℓ m d j : ℕ) :
    idealFirstRegMarginalPlus ℓ m d j = 1 / (2 : ℝ) ^ (ℓ + m) :=
  ehCircuitMeasProbPlus_firstReg_marginal_uniform ℓ m d j

/-- **★★★ EXACT MARGINAL, transported to the kernel expression** (Pillar A output, the input Pillar B needs). -/
theorem lemma7Expr_firstReg_marginal_uniform (ℓ m d j : ℕ) :
    (∑ k : Fin (2 ^ ℓ), ehPlusLemma7Expr ℓ m d
        (Int.bmod (2 ^ m * (k.val : ℤ) - d * j) (2 ^ (ℓ + m)))) = 1 / (2 : ℝ) ^ (ℓ + m) := by
  rw [← ehCircuitMeasProbPlus_firstReg_marginal_uniform ℓ m d j]
  exact Finset.sum_congr rfl (fun k _ => (ehCircuitMeasProbPlus_eq_lemma7Expr ℓ m d j k.val).symm)

/-- **★★★ τ-good Lemma-1 tail, CLOSED (no carried marginal).**  Pillar B ∘ Pillar A. -/
theorem Lemma7TrigammaTail_closed (ℓ m d τ j : ℕ) (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hdlt : d < 2 ^ m) :
    Lemma7TrigammaTail ℓ m d τ j :=
  Lemma7TrigammaTail_of_marginal ℓ m d τ j hℓ hd hdlt (lemma7Expr_firstReg_marginal_uniform ℓ m d j)

/-- **★★★★ IDEAL EKERÅ-2023 LEMMA 1 — CLOSED (no carried hypothesis beyond `ℓ≥1, 0<d<2^m`).**  Both fields
    discharged: `bal_pos` from the exact positive marginal `1/2^{ℓ+m}`, `good_ratio` from
    `Lemma7TrigammaTail_closed` via the cont-82 reduction.  Holds for ANY `balancedJ`. -/
theorem IdealLemma1TauPlus_closed (ℓ m d τ : ℕ) (balancedJ : Finset ℕ)
    (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hdlt : d < 2 ^ m) :
    IdealLemma1TauPlus ℓ m d τ balancedJ :=
  IdealLemma1TauPlus_of_lemma7Tail ℓ m d τ balancedJ
    (fun j _ => by rw [idealFirstRegMarginalPlus_eq ℓ m d j]; positivity)
    (fun j _ => Lemma7TrigammaTail_closed ℓ m d τ j hℓ hd hdlt)

/-! ## §12. Ideal Ekerå-2023 Lemma 2 — REDUCED to a pure cardinality bound (cont-85, via the uniform marginal). -/

/-- **The Ekerå-2023 Lemma-2 CARDINALITY bound (the geometry-of-numbers content, EXPOSED).**  Since the first-register
    marginal is EXACTLY uniform `1/2^{ℓ+m}` (cont-84), the t-balanced mass is `|idealBalancedJPlus|/2^{ℓ+m}`, so
    Lemma 2 `ekeraBalancedFactor ≤ that` is EQUIVALENT to this pure count of the REAL lattice-balanced set (Def 3),
    `ekeraBalancedFactor Δ tE τ · 2^{ℓ+m} ≤ |idealBalancedJPlus ℓ m tE τ|` — NOT a probability/support statement. -/
def IdealBalancedCardBound (ℓ m τ Δ tE : ℕ) : Prop :=
  ekeraBalancedFactor Δ tE τ * (2 : ℝ) ^ (ℓ + m) ≤ ((idealBalancedJPlus ℓ m tE τ).card : ℝ)

/-- **★★★ Ideal Lemma 2 REDUCED to the cardinality bound (cont-85).**  On the EXACT-uniform marginal
    (`idealFirstRegMarginalPlus_eq`), `IdealLemma2BalancedPlus` over the REAL lattice-balanced set
    `idealBalancedJPlus` is EXACTLY the geometry-of-numbers count `IdealBalancedCardBound`.  No fake balanced set;
    the mass is `∑_{j∈balancedJ} 1/2^{ℓ+m} = card/2^{ℓ+m}`. -/
theorem IdealLemma2BalancedPlus_of_card (ℓ m d τ Δ tE : ℕ)
    (hcard : IdealBalancedCardBound ℓ m τ Δ tE) :
    IdealLemma2BalancedPlus ℓ m d τ Δ tE (idealBalancedJPlus ℓ m tE τ) := by
  refine ⟨?_⟩
  rw [Finset.sum_congr rfl (fun j _ => idealFirstRegMarginalPlus_eq ℓ m d j),
      Finset.sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)]
  exact hcard

#verify_clean invSq_sum_le_trigamma
#verify_clean bmod_coset_inj
#verify_clean bmod_coset_res
#verify_clean cosetInvSqTail_le
#verify_clean lemma7RationalTail_le
#verify_clean Lemma7TrigammaTail_of_marginal
#verify_clean ehFiberAmp_kSum
#verify_clean ehCircuitMeasProbPlus_firstReg_marginal_uniform
#verify_clean lemma7Expr_firstReg_marginal_uniform
#verify_clean Lemma7TrigammaTail_closed
#verify_clean IdealLemma1TauPlus_closed
#verify_clean IdealLemma2BalancedPlus_of_card

#verify_clean ehPlusLemma7Expr_nonneg
#verify_clean norm_exp_ofReal_mul_I_eq_one
#verify_clean geom_sum_Ico_norm_le
#verify_clean exp_theta_b_factor
#verify_clean w_sub_one_norm_ge
#verify_clean ehBePlus_eq_Ico
#verify_clean ehLemma7_bSum_norm_le
#verify_clean lemma7_bad_residue_le_inverse_square
#verify_clean bmod_abs_le_half
#verify_clean badTauMassPlus_le_inverse_square_tail

end FormalRV.CFS

#verify_clean FormalRV.CFS.idealFirstRegMarginalPlus_eq
