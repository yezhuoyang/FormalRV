import FormalRV.Shor.EkeraHastad.EkeraEndToEnd
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

/-!
# The Ekerå–Håstad argument distribution has a `1/|α|²` tail

An upper bound on each outcome probability of the Ekerå–Håstad formula `ehProb`: a pair with
nonzero argument `α = {dj + 2^m k}_{2^{ℓ+m}}` has probability at most `2^m / (2^{ℓ+1} α²)`.
Summed over the pairs whose argument is at least `A` in absolute value, the probability is at
most `2^{2m}/A² + 2^m/A`, so at most `2^{-2τ} + 2^{-τ}` for `A = 2^{m+τ}` (Ekerå, DCC 2020,
Lemma 2.2 has the weaker `2^{2-τ}`).

The inner sum over `b` is a geometric sum over consecutive integers, so its squared modulus is at
most `1/sin²(θ/2)`; Jordan's inequality turns this into `(2^{ℓ+m})²/(4α²)`.

Below `|α| < 2^{ℓ+m-5}` the small-angle bound `sin y ≥ y − y³/4` lowers the per-outcome
constant to `41/100` (`ehProb_le_small`; the exact small-angle value is `4/π² ≈ 0.405`), and
the tail beyond `A` is at most `(41/100)(2^{2m}/A² + 2^m/A)` plus the Jordan tail beyond
`2^{ℓ+m-5}` (`eh_far_tight`).
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.TailBound

open scoped BigOperators
open Classical
open FormalRV.CFS.EkeraLemma7
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)

/-! ## A geometric sum of unit phases -/

/-- `|e^{iθ} - 1|² = 4 sin²(θ/2)`. -/
theorem normSq_exp_sub_one (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.normSq_apply]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [hc, hs]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- A unit phase minus one has squared modulus at most `4`. -/
theorem normSq_exp_sub_one_le (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) ≤ 4 := by
  rw [normSq_exp_sub_one]
  nlinarith [Real.sin_sq_le_one (θ / 2)]

/-- `|∑_{t<n} e^{iθt}|² ≤ 1/sin²(θ/2)` when `sin(θ/2) ≠ 0`. -/
theorem normSq_geom_le (n : ℕ) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    Complex.normSq (∑ t ∈ Finset.range n, Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)) ≤
      1 / Real.sin (θ / 2) ^ 2 := by
  set z := Complex.exp ((θ : ℂ) * Complex.I) with hz
  have hterm : ∀ t : ℕ, Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I) = z ^ t := by
    intro t
    rw [hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  have hpos : 0 < Real.sin (θ / 2) ^ 2 := by positivity
  have hz1 : z ≠ 1 := by
    intro h
    have := normSq_exp_sub_one θ
    rw [← hz, h, sub_self, map_zero] at this
    linarith
  rw [geom_sum_eq hz1, Complex.normSq_div, normSq_exp_sub_one]
  have hzn : z ^ n = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hzn]
  have h4 := normSq_exp_sub_one_le (n * θ)
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- A unit phase has squared modulus one. -/
theorem normSq_exp_mul_I (φ : ℝ) : Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- A convex finite set of naturals is an interval. -/
theorem convex_eq_Icc (S : Finset ℕ) (hS : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x ≤ b → x ∈ S) :
    S = Finset.Icc (S.min' hS) (S.max' hS) := by
  ext x
  simp only [Finset.mem_Icc]
  constructor
  · intro hx
    exact ⟨S.min'_le x hx, S.le_max' x hx⟩
  · rintro ⟨h1, h2⟩
    exact hconv _ (S.min'_mem hS) _ (S.max'_mem hS) x h1 h2

/-- `|∑_{b∈S} e^{iK(b-c)a}|² ≤ 1/sin²(Ka/2)` over a convex set of naturals. -/
theorem normSq_convex_le (S : Finset ℕ)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x ≤ b → x ∈ S)
    (K c a : ℝ) (hs : Real.sin (K * a / 2) ≠ 0) :
    Complex.normSq (∑ b ∈ S, Complex.exp (((K * ((b : ℝ) - c) * a : ℝ) : ℂ) * Complex.I)) ≤
      1 / Real.sin (K * a / 2) ^ 2 := by
  rcases S.eq_empty_or_nonempty with h | hS
  · subst h
    simp only [Finset.sum_empty, map_zero]
    positivity
  obtain ⟨lo, hi, hEq⟩ : ∃ lo hi, S = Finset.Icc lo hi := ⟨_, _, convex_eq_Icc S hS hconv⟩
  have hIcc : Finset.Icc lo hi = Finset.Ico lo (hi + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hEq, hIcc, Finset.sum_Ico_eq_sum_range]
  have hsplit : ∀ t : ℕ, Complex.exp (((K * (((lo + t : ℕ) : ℝ) - c) * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((K * ((lo : ℝ) - c) * a : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((K * a) * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hsplit, ← Finset.mul_sum, Complex.normSq_mul, normSq_exp_mul_I, one_mul]
  exact normSq_geom_le _ _ hs

/-- The valid-`b` set of an outcome `e` is convex. -/
theorem ehBe_convex (ℓ m d : ℕ) (e : ℤ) :
    ∀ a ∈ ehBe ℓ m d e, ∀ b ∈ ehBe ℓ m d e, ∀ x, a ≤ x → x ≤ b → x ∈ ehBe ℓ m d e := by
  intro a ha b hb x hax hxb
  simp only [ehBe, Finset.mem_filter, Finset.mem_range] at ha hb ⊢
  have hd : (0 : ℤ) ≤ d := by positivity
  have h1 : (a : ℤ) * d ≤ (x : ℤ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hax) hd
  have h2 : (x : ℤ) * d ≤ (b : ℤ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hxb) hd
  exact ⟨by omega, by linarith [ha.2.1], by linarith [hb.2.2]⟩

/-! ## The per-outcome bound -/

/-- The centered residue lies in `[-M/2, M/2]` for an even modulus `M = 2^{ℓ+m}`. -/
theorem abs_cresid_le (u : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    |cresid u (2 ^ n)| ≤ (2 : ℤ) ^ n / 2 := by
  have hpos : 0 < 2 ^ n := by positivity
  have h1 := Int.le_bmod (x := u) hpos
  have h2 := Int.bmod_lt (x := u) hpos
  have heven : ((2 ^ n : ℕ) : ℤ) = 2 * 2 ^ (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ]; push_cast; ring_nf
  unfold cresid
  rw [abs_le]
  have hh : ((2 : ℤ) ^ n) / 2 = 2 ^ (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
    simp
  push_cast at h1 h2 heven
  rw [heven] at h1 h2
  rw [hh]
  constructor
  · have : 2 * (2 : ℤ) ^ (n - 1) / 2 = 2 ^ (n - 1) := by omega
    omega
  · have : (2 * (2 : ℤ) ^ (n - 1) + 1) / 2 = 2 ^ (n - 1) := by omega
    omega

/-- Jordan's inequality at the argument: `(2|α|/M)² ≤ sin²(πα/M)` for `|α| ≤ M/2`. -/
theorem sin_sq_ge (α M : ℝ) (hM : 0 < M) (hα : |α| ≤ M / 2) :
    (2 * α / M) ^ 2 ≤ Real.sin (Real.pi * α / M) ^ 2 := by
  have hx0 : 0 ≤ Real.pi * |α| / M := by positivity
  have hx1 : Real.pi * |α| / M ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have hsabs : Real.sin (Real.pi * |α| / M) = |Real.sin (Real.pi * α / M)| := by
    rcases le_or_gt 0 α with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [abs_of_nonneg h] at hx1
      linarith [Real.pi_pos]
    · have hneg : 0 ≤ Real.sin (Real.pi * -α / M) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have : 0 < -α := by linarith
          positivity
        · rw [abs_of_neg h] at hx1; linarith [Real.pi_pos]
      rw [abs_of_neg h, show Real.pi * α / M = -(Real.pi * -α / M) by ring, Real.sin_neg,
        abs_neg, abs_of_nonneg hneg]
  have hlhs : 2 / Real.pi * (Real.pi * |α| / M) = 2 * |α| / M := by
    field_simp
  rw [hlhs, hsabs] at hj
  have h0 : 0 ≤ 2 * |α| / M := by positivity
  calc (2 * α / M) ^ 2 = (2 * |α| / M) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    _ ≤ |Real.sin (Real.pi * α / M)| ^ 2 := pow_le_pow_left₀ h0 hj 2
    _ = Real.sin (Real.pi * α / M) ^ 2 := sq_abs _

/-- **Each outcome with nonzero argument `α` has probability at most `2^m / (2^{ℓ+1} α²)`.** -/
theorem ehProb_le (ℓ m d j k : ℕ) (hℓm : 1 ≤ ℓ + m)
    (hα : cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) ≠ 0) :
    ehProb ℓ m d j k ≤ (2 : ℝ) ^ m /
      ((2 : ℝ) ^ (ℓ + 1) * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) ^ 2) := by
  set α : ℤ := cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) with hαdef
  set M : ℝ := (2 : ℝ) ^ (ℓ + m) with hM
  have hMpos : 0 < M := by positivity
  have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast hα
  have hαsq : 0 < (α : ℝ) ^ 2 := by positivity
  have habs : |(α : ℝ)| ≤ M / 2 := by
    have h := abs_cresid_le ((d : ℤ) * j + 2 ^ m * k) (ℓ + m) hℓm
    rw [← hαdef] at h
    have h' : (|α| : ℝ) ≤ (((2 : ℤ) ^ (ℓ + m) / 2 : ℤ) : ℝ) := by exact_mod_cast h
    have hdiv : (((2 : ℤ) ^ (ℓ + m) / 2 : ℤ) : ℝ) = M / 2 := by
      rw [hM, show ℓ + m = (ℓ + m - 1) + 1 by omega, pow_succ,
        Int.mul_ediv_cancel _ (by norm_num)]
      push_cast
      ring
    rw [hdiv] at h'
    exact h'
  -- the half angle
  set K : ℝ := 2 * Real.pi / M with hK
  have hhalf : K * (α : ℝ) / 2 = Real.pi * α / M := by rw [hK]; ring
  have hsin := sin_sq_ge (α : ℝ) M hMpos habs
  rw [← hhalf] at hsin
  have hsq : 0 < (2 * (α : ℝ) / M) ^ 2 := by positivity
  have hsne : Real.sin (K * α / 2) ≠ 0 := by
    intro h; rw [h] at hsin; nlinarith
  -- each `e` term
  have hterm : ∀ e ∈ ehE ℓ m, Complex.normSq (∑ b ∈ ehBe ℓ m d e,
      Complex.exp (((K * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (α : ℝ) : ℝ) : ℂ) * Complex.I)) ≤
        M ^ 2 / (4 * (α : ℝ) ^ 2) := by
    intro e _
    refine (normSq_convex_le _ (ehBe_convex ℓ m d e) K _ _ hsne).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (α : ℝ) / M) ^ 2 * M ^ 2 = 4 * (α : ℝ) ^ 2 := by
      field_simp; ring
    nlinarith
  unfold ehProb
  rw [← hαdef]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := ehE_card_le ℓ m
  have hbound : (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * ∑ e ∈ ehE ℓ m,
    Complex.normSq (∑ b ∈ ehBe ℓ m d e,
      Complex.exp (((K * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (α : ℝ) : ℝ) : ℂ) * Complex.I)) ≤
      (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * ((2 * M) * (M ^ 2 / (4 * (α : ℝ) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hsum.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hM]; exact hcard
  refine le_trans (le_of_eq ?_) (hbound.trans (le_of_eq ?_))
  · rfl
  · rw [hM]
    have e1 : (2 : ℝ) ^ (2 * (2 * ℓ + m)) = ((2 : ℝ) ^ ℓ) ^ 4 * ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    rw [e1, pow_add, pow_succ]
    field_simp
    ring

/-! ## Points spaced by `q` -/

/-- `∑_{t<N} 1/(A+qt)² ≤ 1/A² + 1/(qA)`, by telescoping against `1/(q(A+q(t-1)))`. -/
theorem sum_range_inv_sq_le (A q : ℝ) (hA : 0 < A) (hq : 0 < q) (N : ℕ) :
    ∑ t ∈ Finset.range N, 1 / (A + q * t) ^ 2 ≤ 1 / A ^ 2 + 1 / (q * A) := by
  have key : ∀ n : ℕ, ∑ t ∈ Finset.range (n + 1), 1 / (A + q * t) ^ 2 + 1 / (q * (A + q * n)) ≤
      1 / A ^ 2 + 1 / (q * A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hy : 0 < A + q * n := by positivity
      have hx : 0 < A + q * (n + 1 : ℕ) := by positivity
      have hstep : 1 / (A + q * (n + 1 : ℕ)) ^ 2 + 1 / (q * (A + q * (n + 1 : ℕ))) ≤
          1 / (q * (A + q * n)) := by
        push_cast at hx ⊢
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [mul_pos hq hy, mul_pos hq hq, mul_pos (mul_pos hq hq) hy]
      linarith
  rcases N with _ | n
  · simp; positivity
  · have := key n
    have : 0 < 1 / (q * (A + q * n)) := by positivity
    linarith

/-- **Distinct points `≥ A`, pairwise congruent mod `q`, have `∑ 1/v² ≤ 1/A² + 1/(qA)`.** -/
theorem sum_inv_sq_progression {ι : Type*} (s : Finset ι) (v : ι → ℤ) (A q : ℕ) (hA : 0 < A)
    (hq : 0 < q) (hge : ∀ i ∈ s, (A : ℤ) ≤ v i)
    (hdvd : ∀ i ∈ s, ∀ i' ∈ s, (q : ℤ) ∣ v i - v i')
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, v i = v i' → i = i') :
    ∑ i ∈ s, 1 / ((v i : ℝ) ^ 2) ≤ 1 / (A : ℝ) ^ 2 + 1 / ((q : ℝ) * A) := by
  let φ : ι → ℕ := fun i ↦ ((v i - A) / q).toNat
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφ : ∀ i ∈ s, (A : ℤ) + q * φ i ≤ v i := by
    intro i hi
    have h0 : 0 ≤ (v i - A) / q := Int.ediv_nonneg (by linarith [hge i hi]) (by positivity)
    have h1 := Int.ediv_mul_le (v i - A) hqz
    simp only [φ, Int.toNat_of_nonneg h0]
    linarith
  have hinjφ : Set.InjOn φ s := by
    intro i hi i' hi' h
    apply hinj i hi i' hi'
    have h0 : 0 ≤ (v i - A) / q := Int.ediv_nonneg (by linarith [hge i hi]) (by positivity)
    have h0' : 0 ≤ (v i' - A) / q := Int.ediv_nonneg (by linarith [hge i' hi']) (by positivity)
    have hdiv : (v i - A) / q = (v i' - A) / q := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) h
      simpa only [φ, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] using this
    have hmod : (v i - A) % q = (v i' - A) % q := by
      have e : (v i' - A) - (v i - A) = -(v i - v i') := by ring
      have hm : (v i - A) ≡ (v i' - A) [ZMOD q] :=
        Int.modEq_iff_dvd.mpr (by rw [e]; exact (hdvd i hi i' hi').neg_right)
      exact hm
    have e1 := Int.mul_ediv_add_emod (v i - A) q
    have e2 := Int.mul_ediv_add_emod (v i' - A) q
    rw [hdiv, hmod] at e1
    linarith
  calc ∑ i ∈ s, 1 / ((v i : ℝ) ^ 2)
      ≤ ∑ i ∈ s, 1 / ((A : ℝ) + q * (φ i : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hφ i hi
        have hR : (A : ℝ) + q * (φ i : ℝ) ≤ (v i : ℝ) := by exact_mod_cast h
        have hp : 0 < (A : ℝ) + q * (φ i : ℝ) := by positivity
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hp.le hR 2
    _ = ∑ t ∈ s.image φ, 1 / ((A : ℝ) + q * (t : ℝ)) ^ 2 :=
        (Finset.sum_image (f := fun t : ℕ ↦ 1 / ((A : ℝ) + q * (t : ℝ)) ^ 2) hinjφ).symm
    _ ≤ ∑ t ∈ Finset.range ((s.image φ).sup id + 1), 1 / ((A : ℝ) + q * (t : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          rw [Finset.mem_range]
          have := Finset.le_sup (f := id) ht
          simp only [id] at this
          omega
        · intro t _ _; positivity
    _ ≤ 1 / (A : ℝ) ^ 2 + 1 / ((q : ℝ) * A) :=
        sum_range_inv_sq_le _ _ (by exact_mod_cast hA) (by exact_mod_cast hq) _

/-! ## The tail -/

/-- The argument of the pair `(j, k)`. -/
noncomputable abbrev arg (ℓ m d j k : ℕ) : ℤ := cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m))

/-- The argument is congruent to `dj + 2^m k` modulo `2^{ℓ+m}`. -/
theorem arg_dvd (ℓ m d j k : ℕ) :
    ((2 : ℤ) ^ (ℓ + m)) ∣ ((d : ℤ) * j + 2 ^ m * k) - arg ℓ m d j k := by
  have h : (arg ℓ m d j k) ≡ ((d : ℤ) * j + 2 ^ m * k) [ZMOD ((2 ^ (ℓ + m) : ℕ) : ℤ)] :=
    Int.bmod_emod
  have := h.dvd
  push_cast at this
  exact this

/-- For fixed `j`, arguments differ by multiples of `2^m`. -/
theorem arg_sub_dvd (ℓ m d j k k' : ℕ) :
    ((2 : ℤ) ^ m) ∣ arg ℓ m d j k - arg ℓ m d j k' := by
  have hm : ((2 : ℤ) ^ m) ∣ (2 : ℤ) ^ (ℓ + m) := pow_dvd_pow 2 (by omega)
  have h1 := hm.trans (arg_dvd ℓ m d j k)
  have h2 := hm.trans (arg_dvd ℓ m d j k')
  have h3 : ((2 : ℤ) ^ m) ∣ (2 : ℤ) ^ m * ((k : ℤ) - k') := dvd_mul_right _ _
  have := (h3.sub h1).add h2
  have e : (2 : ℤ) ^ m * ((k : ℤ) - k') - (((d : ℤ) * j + 2 ^ m * k) - arg ℓ m d j k) +
      (((d : ℤ) * j + 2 ^ m * k') - arg ℓ m d j k') = arg ℓ m d j k - arg ℓ m d j k' := by ring
  rwa [e] at this

/-- For fixed `j`, distinct `k < 2^ℓ` have distinct arguments. -/
theorem arg_inj (ℓ m d j k k' : ℕ) (hk : k < 2 ^ ℓ) (hk' : k' < 2 ^ ℓ)
    (h : arg ℓ m d j k = arg ℓ m d j k') : k = k' := by
  have h1 := arg_dvd ℓ m d j k
  have h2 := arg_dvd ℓ m d j k'
  have h3 := h1.sub h2
  have e : (((d : ℤ) * j + 2 ^ m * k) - arg ℓ m d j k) - (((d : ℤ) * j + 2 ^ m * k') -
      arg ℓ m d j k') = (2 : ℤ) ^ m * ((k : ℤ) - k') := by rw [h]; ring
  rw [e, pow_add, mul_comm ((2 : ℤ) ^ ℓ)] at h3
  have h4 : ((2 : ℤ) ^ ℓ) ∣ ((k : ℤ) - k') :=
    Int.dvd_of_mul_dvd_mul_left (by positivity) h3
  have hkz : (k : ℤ) < (2 : ℤ) ^ ℓ := by exact_mod_cast hk
  have hkz' : (k' : ℤ) < (2 : ℤ) ^ ℓ := by exact_mod_cast hk'
  have h5 : |(k : ℤ) - k'| < (2 : ℤ) ^ ℓ := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h4 h5
  omega

/-- **One row of the tail**: for fixed `j`, the pairs with argument at least `A` in absolute
value have total probability at most `2^m/2^ℓ · (1/A² + 1/(2^m A))`. -/
theorem eh_row_far_le (ℓ m d j : ℕ) (hℓm : 1 ≤ ℓ + m) (A : ℕ) (hA : 0 < A) :
    ∑ k ∈ Finset.range (2 ^ ℓ), (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (2 : ℝ) ^ m / (2 : ℝ) ^ ℓ * (1 / (A : ℝ) ^ 2 + 1 / (((2 ^ m : ℕ) : ℝ) * (A : ℝ))) := by
  set c : ℝ := (2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1) with hc
  have hpt : ∀ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
        (if (A : ℤ) ≤ arg ℓ m d j k then c * (1 / ((arg ℓ m d j k : ℝ) ^ 2)) else 0) +
        (if (A : ℤ) ≤ -arg ℓ m d j k then c * (1 / (((-arg ℓ m d j k : ℤ) : ℝ) ^ 2)) else 0) := by
    intro k _
    by_cases hfar : (A : ℤ) ≤ |arg ℓ m d j k|
    · have hne : arg ℓ m d j k ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hfar; omega
      have hb := ehProb_le ℓ m d j k hℓm hne
      have hb' : ehProb ℓ m d j k ≤ c * (1 / ((arg ℓ m d j k : ℝ) ^ 2)) := by
        rw [hc]; refine hb.trans (le_of_eq ?_); field_simp
      rw [ite_eq_left hfar]
      rcases le_abs'.mp hfar with h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        push_cast; rw [neg_sq]; linarith
      · rw [ite_eq_left h, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right hfar]
      have h1 : 0 ≤ (if (A : ℤ) ≤ arg ℓ m d j k then c * (1 / ((arg ℓ m d j k : ℝ) ^ 2))
          else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if (A : ℤ) ≤ -arg ℓ m d j k then
          c * (1 / (((-arg ℓ m d j k : ℤ) : ℝ) ^ 2)) else 0) := by
        split_ifs <;> positivity
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hq : 0 < 2 ^ m := by positivity
  have hpos := sum_inv_sq_progression ((Finset.range (2 ^ ℓ)).filter
      (fun k ↦ (A : ℤ) ≤ arg ℓ m d j k)) (fun k ↦ arg ℓ m d j k) A (2 ^ m) hA hq
    (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k _ k' _ ↦ by push_cast; exact arg_sub_dvd ℓ m d j k k')
    (fun k hk k' hk' h ↦ arg_inj ℓ m d j k k'
      (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hk').1) h)
  have hneg := sum_inv_sq_progression ((Finset.range (2 ^ ℓ)).filter
      (fun k ↦ (A : ℤ) ≤ -arg ℓ m d j k)) (fun k ↦ -arg ℓ m d j k) A (2 ^ m) hA hq
    (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k _ k' _ ↦ by
      have := arg_sub_dvd ℓ m d j k' k
      push_cast
      have e : -arg ℓ m d j k - -arg ℓ m d j k' = arg ℓ m d j k' - arg ℓ m d j k := by ring
      rw [e]; exact this)
    (fun k hk k' hk' h ↦ arg_inj ℓ m d j k k'
      (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hk').1) (by simpa using h))
  have hc0 : 0 ≤ c := by positivity
  have hsplit : (2 : ℝ) ^ m / (2 : ℝ) ^ ℓ = 2 * c := by
    rw [hc, pow_succ]; field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hpos hc0, mul_le_mul_of_nonneg_left hneg hc0]

/-- **The Ekerå–Håstad tail**: the pairs with argument at least `A` in absolute value have
total probability at most `2^{2m}/A² + 2^m/A`. -/
theorem eh_far_le (ℓ m d : ℕ) (hℓm : 1 ≤ ℓ + m) (A : ℕ) (hA : 0 < A) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (2 : ℝ) ^ (2 * m) / (A : ℝ) ^ 2 + (2 : ℝ) ^ m / (A : ℝ) := by
  refine (Finset.sum_le_sum (fun j _ ↦ eh_row_far_le ℓ m d j hℓm A hA)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  rw [show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm], pow_add]
  field_simp

/-- **At `A = 2^{m+τ}` the tail is at most `2^{-2τ} + 2^{-τ}`.** -/
theorem eh_far_le_pow (ℓ m d τ : ℕ) (hℓm : 1 ≤ ℓ + m) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      1 / (2 : ℝ) ^ (2 * τ) + 1 / (2 : ℝ) ^ τ := by
  have h := eh_far_le ℓ m d hℓm (2 ^ (m + τ)) (by positivity)
  push_cast at h
  refine h.trans (le_of_eq ?_)
  rw [show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm],
    show (2 : ℝ) ^ (2 * τ) = ((2 : ℝ) ^ τ) ^ 2 by rw [← pow_mul, mul_comm], pow_add]
  field_simp

/-! ## The centered residue is the smallest representative -/

theorem cresid_eq_of_emod (u w : ℤ) (n : ℕ) (h : u % (n : ℤ) = w % n) :
    cresid u n = cresid w n := by
  unfold cresid; rw [Int.bmod_def, Int.bmod_def, h]

/-- `2^n ∣ u - cresid u`. -/
theorem cresid_dvd (u : ℤ) (n : ℕ) : ((2 : ℤ) ^ n) ∣ u - cresid u (2 ^ n) := by
  have h : (cresid u (2 ^ n)) ≡ u [ZMOD ((2 ^ n : ℕ) : ℤ)] := Int.bmod_emod
  have := h.dvd
  push_cast at this
  exact this

/-- **The centered residue has the least absolute value in its class.** -/
theorem abs_cresid_le_of_dvd (u r : ℤ) (n : ℕ) (hn : 1 ≤ n) (h : ((2 : ℤ) ^ n) ∣ r - u) :
    |cresid u (2 ^ n)| ≤ |r| := by
  have hb := abs_cresid_le u n hn
  have hh : ((2 : ℤ) ^ n) / 2 = 2 ^ (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
    simp
  have htwo : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hh] at hb
  obtain ⟨t, ht⟩ := h.add (cresid_dvd u n)
  have hr : r = cresid u (2 ^ n) + 2 ^ n * t := by linarith
  rcases eq_or_ne t 0 with h0 | h0
  · rw [hr, h0, mul_zero, add_zero]
  · have hpow : (0 : ℤ) < 2 ^ (n - 1) := by positivity
    have ht1 : 1 ≤ |t| := Int.one_le_abs h0
    have h1 : |(2 : ℤ) ^ n * t| = 2 ^ n * |t| := by rw [abs_mul, abs_of_pos (by positivity)]
    have h2 : |(2 : ℤ) ^ n * t| ≤ |r| + |cresid u (2 ^ n)| := by
      have : (2 : ℤ) ^ n * t = r - cresid u (2 ^ n) := by linarith
      rw [this]; exact abs_sub _ _
    nlinarith

/-- `|cresid (-u)| = |cresid u|`. -/
theorem abs_cresid_neg (u : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    |cresid (-u) (2 ^ n)| = |cresid u (2 ^ n)| := by
  apply le_antisymm
  · have := abs_cresid_le_of_dvd (-u) (-cresid u (2 ^ n)) n hn (by
      have h := cresid_dvd u n
      have e : -cresid u (2 ^ n) - -u = u - cresid u (2 ^ n) := by ring
      rw [e]; exact h)
    rwa [abs_neg] at this
  · have := abs_cresid_le_of_dvd u (-cresid (-u) (2 ^ n)) n hn (by
      have h := cresid_dvd (-u) n
      have e : -cresid (-u) (2 ^ n) - u = -u - cresid (-u) (2 ^ n) := by ring
      rw [e]; exact h)
    rwa [abs_neg] at this

/-- `|cresid (a - b)| ≤ |cresid a| + |cresid b|`. -/
theorem abs_cresid_sub_le (a b : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    |cresid (a - b) (2 ^ n)| ≤ |cresid a (2 ^ n)| + |cresid b (2 ^ n)| := by
  refine (abs_cresid_le_of_dvd (a - b) (cresid a (2 ^ n) - cresid b (2 ^ n)) n hn ?_).trans
    (abs_sub _ _)
  have h1 := cresid_dvd a n
  have h2 := cresid_dvd b n
  have e : cresid a (2 ^ n) - cresid b (2 ^ n) - (a - b) =
      (b - cresid b (2 ^ n)) - (a - cresid a (2 ^ n)) := by ring
  rw [e]; exact h2.sub h1

/-! ## The marginal of the first word -/

/-- **Every outcome has probability at most `2/2^{ℓ+m}`.** -/
theorem ehProb_le_max (ℓ m d j k : ℕ) : ehProb ℓ m d j k ≤ 2 / (2 : ℝ) ^ (ℓ + m) := by
  unfold ehProb
  have hterm : ∀ e ∈ ehE ℓ m, Complex.normSq (∑ b ∈ ehBe ℓ m d e,
      Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
        * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I)) ≤
        ((2 : ℝ) ^ ℓ) ^ 2 := by
    intro e _
    rw [Complex.normSq_eq_norm_sq]
    have hn := norm_sum_le (ehBe ℓ m d e) (fun b ↦
      Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
        * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I))
    simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one] at hn
    have hc : ((ehBe ℓ m d e).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have := Finset.card_filter_le (Finset.range (2 ^ ℓ))
        (fun b ↦ 0 ≤ e + (b : ℤ) * (d : ℤ) ∧ e + (b : ℤ) * (d : ℤ) < (2 : ℤ) ^ (ℓ + m))
      rw [Finset.card_range] at this
      exact_mod_cast this
    exact pow_le_pow_left₀ (norm_nonneg _) (hn.trans hc) 2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := ehE_card_le ℓ m
  calc (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * _
      ≤ (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * ((2 * (2 : ℝ) ^ (ℓ + m)) * ((2 : ℝ) ^ ℓ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 2 / (2 : ℝ) ^ (ℓ + m) := by
        rw [show (2 : ℝ) ^ (2 * (2 * ℓ + m)) = ((2 : ℝ) ^ ℓ) ^ 4 * ((2 : ℝ) ^ m) ^ 2 by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf, pow_add]
        field_simp

/-- For fixed `j`, at most two `k` have argument below `2^m` in absolute value. -/
theorem near_card_le (ℓ m d j : ℕ) :
    ((Finset.range (2 ^ ℓ)).filter (fun k ↦ |arg ℓ m d j k| < (2 : ℤ) ^ m)).card ≤ 2 := by
  set S := (Finset.range (2 ^ ℓ)).filter (fun k ↦ |arg ℓ m d j k| < (2 : ℤ) ^ m)
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  let ψ : ℕ → ℕ := fun k ↦ ((arg ℓ m d j k + 2 ^ m) / 2 ^ m).toNat
  have hmem : ∀ k ∈ S, ψ k ∈ Finset.range 2 := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [abs_lt] at hk'
    have h0 : 0 ≤ (arg ℓ m d j k + 2 ^ m) / 2 ^ m := Int.ediv_nonneg (by linarith) hq.le
    have h1 : (arg ℓ m d j k + 2 ^ m) / 2 ^ m < 2 := by
      rw [Int.ediv_lt_iff_lt_mul hq]; linarith
    simp only [ψ, Finset.mem_range]
    omega
  have hinj : Set.InjOn ψ S := by
    intro k hk k' hk' h
    have hk1 := (Finset.mem_filter.mp hk).2
    have hk1' := (Finset.mem_filter.mp hk').2
    rw [abs_lt] at hk1 hk1'
    have h0 : 0 ≤ (arg ℓ m d j k + 2 ^ m) / 2 ^ m := Int.ediv_nonneg (by linarith) hq.le
    have h0' : 0 ≤ (arg ℓ m d j k' + 2 ^ m) / 2 ^ m := Int.ediv_nonneg (by linarith) hq.le
    have hdiv : (arg ℓ m d j k + 2 ^ m) / 2 ^ m = (arg ℓ m d j k' + 2 ^ m) / 2 ^ m := by
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) h
      simpa only [ψ, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] using this
    have hmod : (arg ℓ m d j k + 2 ^ m) % 2 ^ m = (arg ℓ m d j k' + 2 ^ m) % 2 ^ m := by
      have hm : (arg ℓ m d j k + 2 ^ m) ≡ (arg ℓ m d j k' + 2 ^ m) [ZMOD 2 ^ m] := by
        apply Int.modEq_iff_dvd.mpr
        have e : arg ℓ m d j k' + 2 ^ m - (arg ℓ m d j k + 2 ^ m) =
            arg ℓ m d j k' - arg ℓ m d j k := by ring
        rw [e]; exact arg_sub_dvd ℓ m d j k' k
      exact hm
    have e1 := Int.mul_ediv_add_emod (arg ℓ m d j k + 2 ^ m) (2 ^ m)
    have e2 := Int.mul_ediv_add_emod (arg ℓ m d j k' + 2 ^ m) (2 ^ m)
    rw [hdiv, hmod] at e1
    exact arg_inj ℓ m d j k k' (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hk').1) (by linarith)
  have := Finset.card_le_card_of_injOn ψ hmem hinj
  simpa using this

/-- **The first word is at most six times uniform**: `∑_k ehProb(j,k) ≤ 6/2^{ℓ+m}`. -/
theorem eh_marginal_le (ℓ m d j : ℕ) (hℓm : 1 ≤ ℓ + m) :
    ∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k ≤ 6 / (2 : ℝ) ^ (ℓ + m) := by
  have hsplit : ∀ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k =
      (if |arg ℓ m d j k| < (2 : ℤ) ^ m then ehProb ℓ m d j k else 0) +
      (if (((2 ^ m : ℕ) : ℤ)) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) := by
    intro k _
    push_cast
    by_cases h : |arg ℓ m d j k| < (2 : ℤ) ^ m
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hnear : ∑ k ∈ Finset.range (2 ^ ℓ),
      (if |arg ℓ m d j k| < (2 : ℤ) ^ m then ehProb ℓ m d j k else 0) ≤ 4 / (2 : ℝ) ^ (ℓ + m) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum (fun k _ ↦ ehProb_le_max ℓ m d j k)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := near_card_le ℓ m d j
    have hc : ((((Finset.range (2 ^ ℓ)).filter
        (fun k ↦ |arg ℓ m d j k| < (2 : ℤ) ^ m)).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
    calc _ ≤ (2 : ℝ) * (2 / (2 : ℝ) ^ (ℓ + m)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 4 / (2 : ℝ) ^ (ℓ + m) := by ring
  have hfar := eh_row_far_le ℓ m d j hℓm (2 ^ m) (by positivity)
  have hfar' : (2 : ℝ) ^ m / (2 : ℝ) ^ ℓ * (1 / (((2 ^ m : ℕ) : ℝ)) ^ 2 +
      1 / (((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ))) = 2 / (2 : ℝ) ^ (ℓ + m) := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [hfar'] at hfar
  have : (4 : ℝ) / (2 : ℝ) ^ (ℓ + m) + 2 / (2 : ℝ) ^ (ℓ + m) = 6 / (2 : ℝ) ^ (ℓ + m) := by ring
  linarith

/-! ## The classical post-processing: candidates -/

/-- The candidate logarithms of an outcome `(j, k)`: every `d' < 2^m` whose argument is below
`2^{m+τ}`. The post-processing tests each against the public data. -/
noncomputable def cands (ℓ m τ j k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun d' ↦ |arg ℓ m d' j k| < (2 : ℤ) ^ (m + τ))

/-- The candidate-count bound of a first word `j`: the differences `x` with `|x| < 2^m` whose
multiple `xj` lies within `2^{m+τ+1}` of a multiple of `2^{ℓ+m}`. -/
noncomputable def cnt (ℓ m τ j : ℕ) : ℕ :=
  ((Finset.Ioo (-(2 : ℤ) ^ m) ((2 : ℤ) ^ m)).filter
    (fun x ↦ |cresid (x * j) (2 ^ (ℓ + m))| < (2 : ℤ) ^ (m + τ + 1))).card

/-- A close outcome lists the true logarithm among its candidates. -/
theorem mem_cands (ℓ m τ d j k : ℕ) (hd : d < 2 ^ m)
    (hclose : |arg ℓ m d j k| < (2 : ℤ) ^ (m + τ)) : d ∈ cands ℓ m τ j k :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hclose⟩

/-- **An outcome has at most `cnt j` candidates.** -/
theorem card_cands_le (ℓ m τ j k : ℕ) (hℓm : 1 ≤ ℓ + m) :
    (cands ℓ m τ j k).card ≤ cnt ℓ m τ j := by
  rcases (cands ℓ m τ j k).eq_empty_or_nonempty with h | ⟨d₀, hd₀⟩
  · rw [h]; exact Nat.zero_le _
  have hd₀' := Finset.mem_filter.mp hd₀
  apply Finset.card_le_card_of_injOn (fun d' : ℕ ↦ (d' : ℤ) - d₀)
  · intro d' hd'
    dsimp only
    have hd'' := Finset.mem_filter.mp hd'
    have h1 : (d' : ℤ) < 2 ^ m := by exact_mod_cast Finset.mem_range.mp hd''.1
    have h2 : (d₀ : ℤ) < 2 ^ m := by exact_mod_cast Finset.mem_range.mp hd₀'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    have e : ((d' : ℤ) - d₀) * j = ((d' : ℤ) * j + 2 ^ m * k) - ((d₀ : ℤ) * j + 2 ^ m * k) := by
      ring
    rw [e]
    refine (abs_cresid_sub_le _ _ _ hℓm).trans_lt ?_
    have h3 : |arg ℓ m d' j k| < (2 : ℤ) ^ (m + τ) := hd''.2
    have h4 : |arg ℓ m d₀ j k| < (2 : ℤ) ^ (m + τ) := hd₀'.2
    simp only [arg] at h3 h4
    rw [pow_succ]
    linarith
  · intro a _ b _ h
    simp only at h
    omega

/-! ## How many first words have many candidates -/

/-- The centered residue of `y < M` is `y` or `y - M`, so `|cresid y| < B` forces `y < B` or
`M < y + B`. -/
theorem small_of_abs_cresid_lt (y M B : ℕ) (hy : y < M)
    (h : |cresid (y : ℤ) M| < (B : ℤ)) : y < B ∨ M < y + B := by
  unfold cresid at h
  rw [Int.bmod_def, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)] at h
  split_ifs at h with hc
  · rw [abs_lt] at h; omega
  · rw [abs_lt] at h; omega

/-- The multiples `2^v·i`, `i < N`, that lie within `B` of a multiple of `2^v·N`: at most
`2⌊B/2^v⌋ + 1` of them. -/
theorem count_scaled_le (v N B : ℕ) :
    ((Finset.range N).filter
      (fun i ↦ |cresid ((2 ^ v * i : ℕ) : ℤ) (2 ^ v * N)| < (B : ℤ))).card ≤
      2 * (B / 2 ^ v) + 1 := by
  have hp : 0 < 2 ^ v := by positivity
  have hsub : (Finset.range N).filter
      (fun i ↦ |cresid ((2 ^ v * i : ℕ) : ℤ) (2 ^ v * N)| < (B : ℤ)) ⊆
      Finset.range (B / 2 ^ v + 1) ∪ Finset.Ico (N - B / 2 ^ v) N := by
    intro i hi
    obtain ⟨hiN, hc⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hiN
    have hy : 2 ^ v * i < 2 ^ v * N := Nat.mul_lt_mul_of_pos_left hiN hp
    rcases small_of_abs_cresid_lt _ _ _ hy hc with h | h
    · apply Finset.mem_union_left
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
      rw [mul_comm] at h; omega
    · apply Finset.mem_union_right
      rw [Finset.mem_Ico]
      refine ⟨?_, hiN⟩
      have h2 : (N - i) * 2 ^ v ≤ B := by
        rw [Nat.sub_mul, mul_comm N, mul_comm i]; omega
      have := (Nat.le_div_iff_mul_le hp).mpr h2
      omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range, Nat.card_Ico]
  omega

/-- **For `0 < |x| < 2^m ≤ 2^n`, at most `2B + |x|` first words `j < 2^n` put `xj` within `B`
of a multiple of `2^n`.** -/
theorem count_x_le (n m B : ℕ) (hmn : m ≤ n) (x : ℤ) (hx0 : x ≠ 0) (hx : |x| < 2 ^ m) :
    ((Finset.range (2 ^ n)).filter (fun j : ℕ ↦ |cresid (x * (j : ℤ)) (2 ^ n)| < (B : ℤ))).card ≤
      2 * B + x.natAbs := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; have := abs_pos.mpr hx0; simp at hx; omega
    · exact h
  have hn : 1 ≤ n := le_trans hm hmn
  -- the sign of `x` does not matter
  set a := x.natAbs with ha
  have hax : ∀ j : ℕ, |cresid (x * (j : ℤ)) (2 ^ n)| = |cresid ((a * j : ℕ) : ℤ) (2 ^ n)| := by
    intro j
    rcases le_or_gt 0 x with h | h
    · rw [show ((a * j : ℕ) : ℤ) = x * j by push_cast; rw [ha, Int.natCast_natAbs, abs_of_nonneg h]]
    · rw [show x * j = -((a * j : ℕ) : ℤ) by
        push_cast; rw [ha, Int.natCast_natAbs, abs_of_neg h]; ring]
      exact abs_cresid_neg _ n hn
  simp only [hax]
  have ha0 : a ≠ 0 := by rw [ha]; exact Int.natAbs_ne_zero.mpr hx0
  have ham : a < 2 ^ m := by
    have : (a : ℤ) < 2 ^ m := by rw [ha, Int.natCast_natAbs]; exact hx
    exact_mod_cast this
  obtain ⟨v, o, ho, hao⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hvm : v < m := by
    have h1 : 2 ^ v ≤ a := by rw [hao]; exact Nat.le_mul_of_pos_right _ ho.pos
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 ham)
  set M := 2 ^ n with hM
  set N := 2 ^ (n - v) with hN
  have hMN : M = 2 ^ v * N := by rw [hM, hN, ← pow_add]; congr 1; omega
  have hMpos : 0 < M := by positivity
  -- the predicate depends only on the residue mod `M`
  let P : ℕ → Prop := fun y ↦ |cresid (y : ℤ) M| < (B : ℤ)
  have hPmod : ∀ y, P y ↔ P (y % M) := by
    intro y
    simp only [P]
    rw [cresid_eq_of_emod (y : ℤ) ((y % M : ℕ) : ℤ) M
      (by push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)])]
  -- odd multipliers permute `range M`
  let σ : ℕ → ℕ := fun j ↦ (o * j) % M
  have hcop : Nat.Coprime M o := by
    rw [hM]; exact (Nat.Coprime.pow_right n (Odd.coprime_two_right ho)).symm
  have hσinj : Set.InjOn σ (Finset.range M) := by
    intro j hj j' hj' h
    have hj1 := Finset.mem_range.mp hj
    have hj2 := Finset.mem_range.mp hj'
    have hmod : o * j ≡ o * j' [MOD M] := h
    have := Nat.ModEq.cancel_left_of_coprime (m := M) (c := o) hcop hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at this
  have hσimg : (Finset.range M).image σ = Finset.range M := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ hMpos)
    · rw [Finset.card_image_of_injOn hσinj]
  have hstepB : ((Finset.range M).filter (fun j ↦ P (a * j))).card =
      ((Finset.range M).filter (fun j ↦ P (2 ^ v * j))).card := by
    have hcongr : (Finset.range M).filter (fun j ↦ P (a * j)) =
        (Finset.range M).filter (fun j ↦ P (2 ^ v * σ j)) := by
      apply Finset.filter_congr
      intro j _
      rw [hPmod (a * j), hPmod (2 ^ v * σ j)]
      simp only [σ]
      rw [hao, Nat.mul_assoc, Nat.mul_mod (2 ^ v) (o * j), Nat.mul_mod (2 ^ v) (o * j % M),
        Nat.mod_mod]
    rw [hcongr]
    have himg2 : (Finset.range M).filter (fun j ↦ P (2 ^ v * j)) =
        ((Finset.range M).filter (fun j ↦ P (2 ^ v * σ j))).image σ := by
      conv_lhs => rw [← hσimg]
      rw [Finset.filter_image]
    rw [himg2, Finset.card_image_of_injOn (hσinj.mono (Finset.filter_subset _ _))]
  -- reduce `2^v·j` mod `M` to `2^v·(j mod N)`
  have hstepC : ((Finset.range M).filter (fun j ↦ P (2 ^ v * j))).card ≤
      2 ^ v * ((Finset.range N).filter (fun i ↦ P (2 ^ v * i))).card := by
    set S := (Finset.range M).filter (fun j ↦ P (2 ^ v * j))
    have hNpos : 0 < N := by positivity
    have hfib : ∀ i ∈ S.image (fun j ↦ j % N), (S.filter (fun j ↦ j % N = i)).card ≤ 2 ^ v := by
      intro i _
      have := Finset.card_le_card_of_injOn (fun j ↦ j / N) (t := Finset.range (2 ^ v))
        (s := S.filter (fun j ↦ j % N = i)) (by
          intro j hj
          have hj0 := Finset.mem_coe.mp hj
          have hjM := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj0).1).1
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hNpos]
          rw [hMN] at hjM; linarith) (by
          intro j hj j' hj' h
          have e1 := Nat.div_add_mod j N
          have e2 := Nat.div_add_mod j' N
          have r1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          have r2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj')).2
          simp only at h
          rw [h, r1] at e1; rw [r2] at e2
          omega)
      simpa using this
    refine (Finset.card_le_mul_card_image S (2 ^ v) hfib).trans ?_
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, hPj⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hNpos), ?_⟩
    rw [hPmod, hMN, Nat.mul_mod_mul_left] at hPj
    rw [hPmod, hMN, Nat.mul_mod_mul_left, Nat.mod_mod]
    exact hPj
  have hstepD : ((Finset.range N).filter (fun i ↦ P (2 ^ v * i))).card ≤ 2 * (B / 2 ^ v) + 1 := by
    have := count_scaled_le v N B
    simp only [P]
    rw [hMN]
    exact this
  have hB : 2 ^ v * (B / 2 ^ v) ≤ B := Nat.mul_div_le B (2 ^ v)
  have hva : 2 ^ v ≤ a := by rw [hao]; exact Nat.le_mul_of_pos_right _ ho.pos
  have hfinal : ((Finset.range M).filter (fun j ↦ P (a * j))).card ≤ 2 * B + a := by
    rw [hstepB]
    calc _ ≤ 2 ^ v * ((Finset.range N).filter (fun i ↦ P (2 ^ v * i))).card := hstepC
      _ ≤ 2 ^ v * (2 * (B / 2 ^ v) + 1) := Nat.mul_le_mul_left _ hstepD
      _ ≤ 2 * B + a := by nlinarith
  simpa only [P] using hfinal

/-- **The candidate counts sum to at most `2^{ℓ+m} + 2^{m+1}(2^{m+τ+2} + 2^m)`.** -/
theorem sum_cnt_le (ℓ m τ : ℕ) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), cnt ℓ m τ j ≤
      2 ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m) := by
  set I := Finset.Ioo (-(2 : ℤ) ^ m) ((2 : ℤ) ^ m)
  set B := 2 ^ (m + τ + 1)
  have hswap : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), cnt ℓ m τ j =
      ∑ x ∈ I, ((Finset.range (2 ^ (ℓ + m))).filter
        (fun j : ℕ ↦ |cresid (x * (j : ℤ)) (2 ^ (ℓ + m))| < ((B : ℕ) : ℤ))).card := by
    simp only [cnt, Finset.card_filter, B]
    push_cast
    exact Finset.sum_comm
  rw [hswap]
  have hpt : ∀ x ∈ I, ((Finset.range (2 ^ (ℓ + m))).filter
      (fun j : ℕ ↦ |cresid (x * (j : ℤ)) (2 ^ (ℓ + m))| < ((B : ℕ) : ℤ))).card ≤
      (if x = 0 then 2 ^ (ℓ + m) else 0) + (2 * B + 2 ^ m) := by
    intro x hx
    rcases eq_or_ne x 0 with h | h
    · rw [ite_eq_left h]
      have := Finset.card_filter_le (Finset.range (2 ^ (ℓ + m)))
        (fun j : ℕ ↦ |cresid (x * (j : ℤ)) (2 ^ (ℓ + m))| < ((B : ℕ) : ℤ))
      rw [Finset.card_range] at this
      exact this.trans (Nat.le_add_right _ _)
    · rw [ite_eq_right h, zero_add]
      have hxm : |x| < 2 ^ m := by
        rw [abs_lt]; exact ⟨(Finset.mem_Ioo.mp hx).1, (Finset.mem_Ioo.mp hx).2⟩
      have hxa : x.natAbs < 2 ^ m := by
        have : (x.natAbs : ℤ) < 2 ^ m := by rw [Int.natCast_natAbs]; exact hxm
        exact_mod_cast this
      exact (count_x_le (ℓ + m) m B (by omega) x h hxm).trans (by omega)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' I 0 (fun _ ↦ 2 ^ (ℓ + m)),
    ite_eq_left (Finset.mem_Ioo.mpr ⟨by
      have : (0 : ℤ) < 2 ^ m := by positivity
      linarith, by positivity⟩),
    Finset.sum_const, smul_eq_mul]
  have hI : I.card ≤ 2 ^ (m + 1) := by
    rw [Int.card_Ioo]
    have : (2 : ℤ) ^ m - -(2 : ℤ) ^ m - 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; linarith
    have h2 : ((2 ^ (m + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (m + 1) := by push_cast; rfl
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (2 * B + 2 ^ m) hI) _

/-- **The outcomes whose first word has more than `V` candidates have probability at most
`6·(∑_j cnt j) / (2^{ℓ+m}·V)`** (the first word is at most six times uniform; Markov). -/
theorem eh_bad_le (ℓ m d τ V : ℕ) (hℓm : 1 ≤ ℓ + m) (hV : 0 < V) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if V < cnt ℓ m τ j then ehProb ℓ m d j k else 0) ≤
      6 * (∑ j ∈ Finset.range (2 ^ (ℓ + m)), (cnt ℓ m τ j : ℝ)) / ((2 : ℝ) ^ (ℓ + m) * V) := by
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  have hpt : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if V < cnt ℓ m τ j then ehProb ℓ m d j k else 0) ≤
      6 / (2 : ℝ) ^ (ℓ + m) * ((cnt ℓ m τ j : ℝ) / V) := by
    intro j _
    by_cases h : V < cnt ℓ m τ j
    · simp only [ite_eq_left h]
      refine (eh_marginal_le ℓ m d j hℓm).trans ?_
      have : (1 : ℝ) ≤ (cnt ℓ m τ j : ℝ) / V := by
        rw [le_div_iff₀ hVpos, one_mul]; exact_mod_cast h.le
      have h6 : (0 : ℝ) ≤ 6 / (2 : ℝ) ^ (ℓ + m) := by positivity
      nlinarith
    · simp only [ite_eq_right h, Finset.sum_const_zero]
      positivity
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_div]
  field_simp

/-- **The failure mass of the Ekerå–Håstad outcome distribution.** An outcome `(j, k)`
succeeds when its argument is below `2^{m+τ}` (so `d` is among its candidates, `mem_cands`) and
its first word has at most `V` candidates (`card_cands_le`). The other outcomes have total
probability at most `2^{-2τ} + 2^{-τ} + 6(2^{ℓ+m} + 2^{m+1}(2^{m+τ+2} + 2^m))/(2^{ℓ+m} V)`. -/
theorem eh_fail_le (ℓ m d τ V : ℕ) (hℓm : 1 ≤ ℓ + m) (hV : 0 < V) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if |arg ℓ m d j k| < (2 : ℤ) ^ (m + τ) ∧ cnt ℓ m τ j ≤ V then 0 else ehProb ℓ m d j k) ≤
      1 / (2 : ℝ) ^ (2 * τ) + 1 / (2 : ℝ) ^ τ +
        6 * ((2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m)) /
          ((2 : ℝ) ^ (ℓ + m) * V) := by
  have hpt : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∀ k ∈ Finset.range (2 ^ ℓ),
      (if |arg ℓ m d j k| < (2 : ℤ) ^ (m + τ) ∧ cnt ℓ m τ j ≤ V then 0 else ehProb ℓ m d j k) ≤
      (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) +
      (if V < cnt ℓ m τ j then ehProb ℓ m d j k else 0) := by
    intro j _ k _
    have h0 : 0 ≤ ehProb ℓ m d j k := by
      unfold ehProb
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    split_ifs <;> first | linarith | omega
  have hsum : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if |arg ℓ m d j k| < (2 : ℤ) ^ (m + τ) ∧ cnt ℓ m τ j ≤ V then 0 else ehProb ℓ m d j k) ≤
      (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0)) +
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if V < cnt ℓ m τ j then ehProb ℓ m d j k else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (hpt j hj)
  have hfar := eh_far_le_pow ℓ m d τ hℓm
  have hbad := eh_bad_le ℓ m d τ V hℓm hV
  have hcnt : (∑ j ∈ Finset.range (2 ^ (ℓ + m)), (cnt ℓ m τ j : ℝ)) ≤
      (2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m) := by
    have := sum_cnt_le ℓ m τ
    exact_mod_cast this
  have hden : (0 : ℝ) < (2 : ℝ) ^ (ℓ + m) * V := by positivity
  have hbad' : 6 * (∑ j ∈ Finset.range (2 ^ (ℓ + m)), (cnt ℓ m τ j : ℝ)) /
      ((2 : ℝ) ^ (ℓ + m) * V) ≤ 6 * ((2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) *
        (2 * 2 ^ (m + τ + 1) + 2 ^ m)) / ((2 : ℝ) ^ (ℓ + m) * V) := by
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  linarith

/-! ## Plain enumeration: the expected number of candidates -/

/-- **The expected number of candidates of one run.** The classical step lists every
candidate of the observed pair (`cands`) and tests each; `d` is on the list whenever the pair is
close (`mem_cands`). Over the Ekerå–Håstad outcome distribution the list has expected length at
most `6·(2^{ℓ+m} + 2^{m+1}(2^{m+τ+2} + 2^m))/2^{ℓ+m}`. -/
theorem eh_expected_cands_le (ℓ m d τ : ℕ) (hℓm : 1 ≤ ℓ + m) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      ehProb ℓ m d j k * ((cands ℓ m τ j k).card : ℝ) ≤
      6 * ((2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m)) /
        (2 : ℝ) ^ (ℓ + m) := by
  have hrow : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      ehProb ℓ m d j k * ((cands ℓ m τ j k).card : ℝ) ≤
        6 / (2 : ℝ) ^ (ℓ + m) * (cnt ℓ m τ j : ℝ) := by
    intro j _
    calc ∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k * ((cands ℓ m τ j k).card : ℝ)
        ≤ ∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k * (cnt ℓ m τ j : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          have h0 : 0 ≤ ehProb ℓ m d j k := by
            unfold ehProb
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
          have hc : ((cands ℓ m τ j k).card : ℝ) ≤ (cnt ℓ m τ j : ℝ) := by
            exact_mod_cast card_cands_le ℓ m τ j k hℓm
          exact mul_le_mul_of_nonneg_left hc h0
      _ = (∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k) * (cnt ℓ m τ j : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 6 / (2 : ℝ) ^ (ℓ + m) * (cnt ℓ m τ j : ℝ) :=
          mul_le_mul_of_nonneg_right (eh_marginal_le ℓ m d j hℓm) (by positivity)
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.mul_sum]
  have hcnt : (∑ j ∈ Finset.range (2 ^ (ℓ + m)), (cnt ℓ m τ j : ℝ)) ≤
      (2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m) := by
    have := sum_cnt_le ℓ m τ
    exact_mod_cast this
  calc 6 / (2 : ℝ) ^ (ℓ + m) * ∑ j ∈ Finset.range (2 ^ (ℓ + m)), (cnt ℓ m τ j : ℝ)
      ≤ 6 / (2 : ℝ) ^ (ℓ + m) *
          ((2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m)) :=
        mul_le_mul_of_nonneg_left hcnt (by positivity)
    _ = 6 * ((2 : ℝ) ^ (ℓ + m) + 2 ^ (m + 1) * (2 * 2 ^ (m + τ + 1) + 2 ^ m)) /
          (2 : ℝ) ^ (ℓ + m) := by ring

/-! ## The small-angle constant

For `|α| < 2^{ℓ+m-5}` the half angle `πα/2^{ℓ+m}` is below `π/32`, where `sin y ≥ y - y³/4`
replaces Jordan's `sin y ≥ 2y/π`; the per-outcome constant drops from `1` to `41/100`
(the exact small-angle value is `4/π² ≈ 0.405`). -/

/-- `x²(1 - x²/4)² ≤ sin² x` for `|x| ≤ 1`. -/
theorem sin_sq_ge_small (x : ℝ) (hx : |x| ≤ 1) :
    x ^ 2 * (1 - x ^ 2 / 4) ^ 2 ≤ Real.sin x ^ 2 := by
  have key : ∀ y : ℝ, 0 < y → y ≤ 1 → y ^ 2 * (1 - y ^ 2 / 4) ^ 2 ≤ Real.sin y ^ 2 := by
    intro y hy hy1
    have h := Real.sin_gt_sub_cube hy
    have h3 : 0 ≤ y ^ 3 := by positivity
    have h0 : 0 ≤ y * (1 - y ^ 2 / 4) := mul_nonneg hy.le (by nlinarith)
    have h1 : y * (1 - y ^ 2 / 4) ≤ Real.sin y := by nlinarith
    calc y ^ 2 * (1 - y ^ 2 / 4) ^ 2 = (y * (1 - y ^ 2 / 4)) ^ 2 := by ring
      _ ≤ Real.sin y ^ 2 := pow_le_pow_left₀ h0 h1 2
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (-x) (by linarith) (by rw [abs_of_neg h] at hx; linarith)
    rwa [Real.sin_neg, neg_sq, neg_sq] at this
  · subst h; simp
  · exact key x h (by rw [abs_of_pos h] at hx; exact hx)

/-- The per-outcome bound through any lower bound `s` on `sin²(πα/2^{ℓ+m})`. -/
theorem ehProb_le_inv_sin (ℓ m d j k : ℕ) (s : ℝ) (hs : 0 < s)
    (hsin : s ≤ Real.sin (Real.pi * (arg ℓ m d j k : ℝ) / (2 : ℝ) ^ (ℓ + m)) ^ 2) :
    ehProb ℓ m d j k ≤ (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m))) * ((2 * (2 : ℝ) ^ (ℓ + m)) * (1 / s)) := by
  set α : ℤ := arg ℓ m d j k with hαdef
  set M : ℝ := (2 : ℝ) ^ (ℓ + m) with hM
  set K : ℝ := 2 * Real.pi / M with hK
  have hMpos : 0 < M := by positivity
  have hhalf : K * (α : ℝ) / 2 = Real.pi * α / M := by rw [hK]; field_simp
  rw [← hhalf] at hsin
  have hsne : Real.sin (K * α / 2) ≠ 0 := by
    intro h; rw [h] at hsin; simp at hsin; linarith
  have hterm : ∀ e ∈ ehE ℓ m, Complex.normSq (∑ b ∈ ehBe ℓ m d e,
      Complex.exp (((K * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (α : ℝ) : ℝ) : ℂ) * Complex.I)) ≤
      1 / s := by
    intro e _
    refine (normSq_convex_le _ (ehBe_convex ℓ m d e) K _ _ hsne).trans ?_
    exact one_div_le_one_div_of_le hs hsin
  unfold ehProb
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := ehE_card_le ℓ m
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) (hsum.trans ?_)
  · rfl
  · exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **Small-angle per-outcome bound**: for `0 < |α|` and `32|α| < 2^{ℓ+m}`,
`ehProb ≤ (41/100)·2^m/(2^{ℓ+1}α²)`. -/
theorem ehProb_le_small (ℓ m d j k : ℕ) (hα : arg ℓ m d j k ≠ 0)
    (hsmall : 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)) :
    ehProb ℓ m d j k ≤ 41 / 100 * ((2 : ℝ) ^ m /
      ((2 : ℝ) ^ (ℓ + 1) * ((arg ℓ m d j k : ℤ) : ℝ) ^ 2)) := by
  set α : ℤ := arg ℓ m d j k with hαdef
  set M : ℝ := (2 : ℝ) ^ (ℓ + m) with hM
  have hMpos : 0 < M := by positivity
  have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast hα
  have hαsq : 0 < (α : ℝ) ^ 2 := by positivity
  set x : ℝ := Real.pi * α / M with hx
  have hsmallR : 32 * |(α : ℝ)| < M := by
    have : ((32 * |α| : ℤ) : ℝ) < (((2 : ℤ) ^ (ℓ + m) : ℤ) : ℝ) := by exact_mod_cast hsmall
    push_cast at this; rw [hM]; exact this
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hxabs : |x| ≤ 1 / 10 := by
    rw [hx, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hMpos, div_le_iff₀ hMpos]
    nlinarith [abs_nonneg (α : ℝ)]
  have hxsq : x ^ 2 ≤ 1 / 100 := by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  have hsin := sin_sq_ge_small x (by linarith)
  have hfac : (99 / 100 : ℝ) ≤ (1 - x ^ 2 / 4) ^ 2 := by nlinarith
  have hxpos : 0 < x ^ 2 := by
    have : x ≠ 0 := by
      rw [hx]; exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hαR) hMpos.ne'
    positivity
  have hs : 99 / 100 * x ^ 2 ≤ Real.sin x ^ 2 := by nlinarith
  have hb := ehProb_le_inv_sin ℓ m d j k (99 / 100 * x ^ 2) (by positivity) (by rw [← hx]; exact hs)
  refine hb.trans ?_
  -- `(1/2^{2(2ℓ+m)})·2M·M²/(0.99 π² α²) = 200/(99π²) · 2^m/(2^ℓ α²)` and `200/(99π²) ≤ 41/200`
  have e1 : (2 : ℝ) ^ (2 * (2 * ℓ + m)) = ((2 : ℝ) ^ ℓ) ^ 4 * ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hpi2 : (98596 / 10000 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hx2 : x ^ 2 = Real.pi ^ 2 * (α : ℝ) ^ 2 / M ^ 2 := by rw [hx]; ring
  have hMpq : M = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ m := by rw [hM, pow_add]
  rw [hx2, e1, show (2 : ℝ) ^ (ℓ + 1) = 2 ^ ℓ * 2 from pow_succ 2 ℓ,
    show (2 : ℝ) ^ (ℓ + m) = M from rfl, hMpq]
  have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  have hpi0 : 0 < Real.pi ^ 2 := by positivity
  have lhs : 1 / (((2 : ℝ) ^ ℓ) ^ 4 * ((2 : ℝ) ^ m) ^ 2) * (2 * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m) *
      (1 / (99 / 100 * (Real.pi ^ 2 * (α : ℝ) ^ 2 / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m) ^ 2)))) =
      200 * (2 : ℝ) ^ m / (99 * (2 : ℝ) ^ ℓ * Real.pi ^ 2 * (α : ℝ) ^ 2) := by
    field_simp; ring
  rw [lhs, div_le_iff₀ (by positivity)]
  have rhs : 41 / 100 * ((2 : ℝ) ^ m / ((2 : ℝ) ^ ℓ * 2 * (α : ℝ) ^ 2)) *
      (99 * (2 : ℝ) ^ ℓ * Real.pi ^ 2 * (α : ℝ) ^ 2) =
      41 * 99 / 200 * (2 : ℝ) ^ m * Real.pi ^ 2 := by
    field_simp; ring
  rw [rhs]
  nlinarith

/-- One row of the small-angle band `A ≤ |α|`, `32|α| < 2^{ℓ+m}`. -/
theorem eh_row_band_le (ℓ m d j : ℕ) (A : ℕ) (hA : 0 < A) :
    ∑ k ∈ Finset.range (2 ^ ℓ), (if (A : ℤ) ≤ |arg ℓ m d j k| ∧
        32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m) then ehProb ℓ m d j k else 0) ≤
      41 / 100 * ((2 : ℝ) ^ m / (2 : ℝ) ^ ℓ *
        (1 / (A : ℝ) ^ 2 + 1 / (((2 ^ m : ℕ) : ℝ) * (A : ℝ)))) := by
  set c : ℝ := 41 / 100 * ((2 : ℝ) ^ m / (2 : ℝ) ^ (ℓ + 1)) with hc
  have hpt : ∀ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
        then ehProb ℓ m d j k else 0) ≤
        (if (A : ℤ) ≤ arg ℓ m d j k then c * (1 / ((arg ℓ m d j k : ℝ) ^ 2)) else 0) +
        (if (A : ℤ) ≤ -arg ℓ m d j k then c * (1 / (((-arg ℓ m d j k : ℤ) : ℝ) ^ 2)) else 0) := by
    intro k _
    by_cases hfar : (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
    · have hne : arg ℓ m d j k ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hfar; omega
      have hb := ehProb_le_small ℓ m d j k hne hfar.2
      have hb' : ehProb ℓ m d j k ≤ c * (1 / ((arg ℓ m d j k : ℝ) ^ 2)) := by
        rw [hc]; refine hb.trans (le_of_eq ?_); field_simp
      rw [ite_eq_left hfar]
      rcases le_abs'.mp hfar.1 with h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        push_cast; rw [neg_sq]; linarith
      · rw [ite_eq_left h, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right hfar]
      have h1 : 0 ≤ (if (A : ℤ) ≤ arg ℓ m d j k then c * (1 / ((arg ℓ m d j k : ℝ) ^ 2))
          else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if (A : ℤ) ≤ -arg ℓ m d j k then
          c * (1 / (((-arg ℓ m d j k : ℤ) : ℝ) ^ 2)) else 0) := by split_ifs <;> positivity
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hq : 0 < 2 ^ m := by positivity
  have hpos := sum_inv_sq_progression ((Finset.range (2 ^ ℓ)).filter
      (fun k ↦ (A : ℤ) ≤ arg ℓ m d j k)) (fun k ↦ arg ℓ m d j k) A (2 ^ m) hA hq
    (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k _ k' _ ↦ by push_cast; exact arg_sub_dvd ℓ m d j k k')
    (fun k hk k' hk' h ↦ arg_inj ℓ m d j k k'
      (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hk').1) h)
  have hneg := sum_inv_sq_progression ((Finset.range (2 ^ ℓ)).filter
      (fun k ↦ (A : ℤ) ≤ -arg ℓ m d j k)) (fun k ↦ -arg ℓ m d j k) A (2 ^ m) hA hq
    (fun k hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k _ k' _ ↦ by
      have := arg_sub_dvd ℓ m d j k' k
      push_cast
      have e : -arg ℓ m d j k - -arg ℓ m d j k' = arg ℓ m d j k' - arg ℓ m d j k := by ring
      rw [e]; exact this)
    (fun k hk k' hk' h ↦ arg_inj ℓ m d j k k'
      (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hk').1) (by simpa using h))
  have hc0 : 0 ≤ c := by positivity
  have hsplit : 41 / 100 * ((2 : ℝ) ^ m / (2 : ℝ) ^ ℓ) = 2 * c := by
    rw [hc, pow_succ]; field_simp
  rw [← mul_assoc, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hpos hc0, mul_le_mul_of_nonneg_left hneg hc0]

/-- **The tight Ekerå–Håstad tail**: the outcomes with `|α| ≥ 2^{m+τ}` have probability at
most `(41/100)(2^{-2τ} + 2^{-τ}) + 2^{2m}/(2^{ℓ+m-5})² + 2^m/2^{ℓ+m-5}`. -/
theorem eh_far_tight (ℓ m d τ : ℕ) (hℓm : 5 ≤ ℓ + m) :
    ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      41 / 100 * (1 / (2 : ℝ) ^ (2 * τ) + 1 / (2 : ℝ) ^ τ) +
        ((2 : ℝ) ^ (2 * m) / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ) ^ 2 +
          (2 : ℝ) ^ m / ((2 ^ (ℓ + m - 5) : ℕ) : ℝ)) := by
  set A : ℕ := 2 ^ (m + τ)
  set A' : ℕ := 2 ^ (ℓ + m - 5)
  have hA : 0 < A := by positivity
  have hA' : 0 < A' := by positivity
  have hsplit : ∀ j ∈ Finset.range (2 ^ (ℓ + m)), ∀ k ∈ Finset.range (2 ^ ℓ),
      (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
        then ehProb ℓ m d j k else 0) +
      (if (A' : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) := by
    intro j _ k _
    have h0 : 0 ≤ ehProb ℓ m d j k := by
      unfold ehProb
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    have hAc : (A : ℤ) = 2 ^ (m + τ) := by push_cast [A]; rfl
    have hA'c : (32 : ℤ) * A' = 2 ^ (ℓ + m) := by
      push_cast [A']; rw [show (32 : ℤ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    split_ifs <;> first | linarith | omega
  have hsum : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (2 : ℤ) ^ (m + τ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) ≤
      (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
          then ehProb ℓ m d j k else 0)) +
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (if (A' : ℤ) ≤ |arg ℓ m d j k| then ehProb ℓ m d j k else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (hsplit j hj)
  have hband : ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      (if (A : ℤ) ≤ |arg ℓ m d j k| ∧ 32 * |arg ℓ m d j k| < (2 : ℤ) ^ (ℓ + m)
        then ehProb ℓ m d j k else 0) ≤ 41 / 100 * (1 / (2 : ℝ) ^ (2 * τ) + 1 / (2 : ℝ) ^ τ) := by
    refine (Finset.sum_le_sum (fun j _ ↦ eh_row_band_le ℓ m d j A hA)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast [A]
    rw [show (2 : ℝ) ^ (2 * τ) = ((2 : ℝ) ^ τ) ^ 2 by rw [← pow_mul, mul_comm], pow_add, pow_add]
    field_simp
  have hfar := eh_far_le ℓ m d (by omega) A' hA'
  linarith

#verify_clean ehProb_le
#verify_clean eh_far_le
#verify_clean eh_far_le_pow
#verify_clean ehProb_le_max
#verify_clean eh_marginal_le
#verify_clean card_cands_le
#verify_clean count_x_le
#verify_clean sum_cnt_le
#verify_clean eh_bad_le
#verify_clean eh_fail_le
#verify_clean eh_expected_cands_le
#verify_clean ehProb_le_small
#verify_clean eh_row_band_le
#verify_clean eh_far_tight

end FormalRV.Shor.EkeraHastad.TailBound
