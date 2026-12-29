import FormalRV.Verifier.ProofGate
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.BourbakiWitt

/-!
# Points of the Ekerå–Håstad lattice in a disk — elementary pieces

`L_j = {(a, y) ∈ ℤ² : y ≡ a·j (mod M)}`. The candidates of an outcome are the points of a coset
of `L_j` in a disk; they are counted on lines parallel to a shortest vector `b₁ = (p, q)`.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.Lattice2D

open scoped BigOperators

/-- **1-D packing**: reals in `[-w, w]`, pairwise at least `δ > 0` apart, number at most
`2w/δ + 1`. -/
theorem card_le_of_separated (T : Finset ℝ) (w δ : ℝ) (hδ : 0 < δ) (hw0 : 0 ≤ w)
    (hw : ∀ t ∈ T, |t| ≤ w) (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → δ ≤ |t - t'|) :
    (T.card : ℝ) ≤ 2 * w / δ + 1 := by
  rcases T.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · subst h; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  let φ : ℝ → ℕ := fun t ↦ ⌊(t + w) / δ⌋₊
  have hinj : Set.InjOn φ T := by
    intro t ht t' ht' h
    by_contra hne
    have hs := hsep t ht t' ht' hne
    have h1 := Nat.floor_le (show 0 ≤ (t + w) / δ by
      have := hw t ht; rw [abs_le] at this; apply div_nonneg _ hδ.le; linarith)
    have h2 := Nat.lt_floor_add_one ((t + w) / δ)
    have h3 := Nat.floor_le (show 0 ≤ (t' + w) / δ by
      have := hw t' ht'; rw [abs_le] at this; apply div_nonneg _ hδ.le; linarith)
    have h4 := Nat.lt_floor_add_one ((t' + w) / δ)
    simp only [φ] at h
    rw [h] at h1 h2
    have e1 : (t + w) / δ - (t' + w) / δ = (t - t') / δ := by ring
    have : |(t - t') / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    linarith
  have hmaps : ∀ t ∈ T, φ t ∈ Finset.range (⌊2 * w / δ⌋₊ + 1) := by
    intro t ht
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := hw t ht; rw [abs_le] at this
    rw [div_le_div_iff_of_pos_right hδ]; linarith
  have hc := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_range] at hc
  have : ((⌊2 * w / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * w / δ + 1 := by
    push_cast
    have := Nat.floor_le (show 0 ≤ 2 * w / δ by positivity)
    linarith
  calc (T.card : ℝ) ≤ ((⌊2 * w / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * w / δ + 1 := this

/-- The along/across decomposition relative to `b = (p, q)`:
`(p a + q y)² + (p y - q a)² = (p² + q²)(a² + y²)`. -/
theorem along_across (p q a y : ℝ) :
    (p * a + q * y) ^ 2 + (p * y - q * a) ^ 2 = (p ^ 2 + q ^ 2) * (a ^ 2 + y ^ 2) := by ring

/-- **Coset points have cross products congruent mod `M`** relative to any lattice vector
`b = (p, q)`, `q ≡ p j`: for `(a, y), (a', y')` with `y ≡ a j + c`, `y' ≡ a' j + c`,
`M ∣ p (y - y') - q (a - a')`. -/
theorem cross_dvd (M j c p q a y a' y' : ℤ) (hb : M ∣ q - p * j)
    (h : M ∣ y - (a * j + c)) (h' : M ∣ y' - (a' * j + c)) :
    M ∣ p * (y - y') - q * (a - a') := by
  have e : p * (y - y') - q * (a - a') =
      p * ((y - (a * j + c)) - (y' - (a' * j + c))) - (q - p * j) * (a - a') := by ring
  rw [e]
  exact (dvd_mul_of_dvd_right (h.sub h') p).sub (dvd_mul_of_dvd_left hb _)

/-! ## Chords of a disk on equally spaced lines -/

open MeasureTheory

/-- `∫_{-R}^{R} √(R² - x²) dx = πR²/2`. -/
theorem integral_half_disk (R : ℝ) (hR : 0 ≤ R) :
    ∫ x in (-R)..R, Real.sqrt (R ^ 2 - x ^ 2) = Real.pi * R ^ 2 / 2 := by
  rcases hR.eq_or_lt with h | h
  · subst h; simp
  have hc := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ Real.sqrt (R ^ 2 - x ^ 2)) (a := -1) (b := 1) h.ne'
  have hscale : ∀ u : ℝ, Real.sqrt (R ^ 2 - (R * u) ^ 2) = R * Real.sqrt (1 - u ^ 2) := by
    intro u
    rw [show R ^ 2 - (R * u) ^ 2 = R ^ 2 * (1 - u ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
  simp only [hscale] at hc
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, mul_neg, mul_one] at hc
  rw [smul_eq_mul] at hc
  field_simp at hc
  linarith

/-- **Chords on separated lines**: heights `h ∈ H` in `[-R, R]`, pairwise at least `s` apart,
have `∑ √(R² - h²) ≤ πR²/(2s) + 3R`. -/
theorem sum_chords_le (R s : ℝ) (hR : 0 ≤ R) (hs : 0 < s) (H : Finset ℝ)
    (hH : ∀ h ∈ H, |h| ≤ R) (hsep : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → s ≤ |h - h'|) :
    ∑ h ∈ H, Real.sqrt (R ^ 2 - h ^ 2) ≤ Real.pi * R ^ 2 / (2 * s) + 3 * R := by
  set f : ℝ → ℝ := fun x ↦ Real.sqrt (R ^ 2 - x ^ 2) with hf
  have hfc : Continuous f := by
    rw [hf]; exact Real.continuous_sqrt.comp (by continuity)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ Real.sqrt_nonneg _
  have hfR : ∀ x, f x ≤ R := by
    intro x
    rw [hf]; dsimp only
    calc Real.sqrt (R ^ 2 - x ^ 2) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      _ = R := Real.sqrt_sq hR
  -- split into the heights away from zero and the ones near zero
  set Hf := H.filter (fun h ↦ s ≤ |h|)
  set Hc := H.filter (fun h ↦ ¬ s ≤ |h|)
  have hsplit : ∑ h ∈ H, f h = ∑ h ∈ Hf, f h + ∑ h ∈ Hc, f h :=
    (Finset.sum_filter_add_sum_filter_not H _ _).symm
  -- near zero: at most three heights, each at most `R`
  have hnear : ∑ h ∈ Hc, f h ≤ 3 * R := by
    have hcard : (Hc.card : ℝ) ≤ 3 := by
      have := card_le_of_separated (Hc) s s hs hs.le
        (fun h hh ↦ (not_le.mp (Finset.mem_filter.mp hh).2).le)
        (fun h hh h' hh' hne ↦ hsep h (Finset.mem_filter.mp hh).1 h'
          (Finset.mem_filter.mp hh').1 hne)
      have e : 2 * s / s + 1 = 3 := by field_simp; ring
      linarith
    calc ∑ h ∈ Hc, f h ≤ ∑ _h ∈ Hc, R := Finset.sum_le_sum (fun h _ ↦ hfR h)
      _ = Hc.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * R := mul_le_mul_of_nonneg_right hcard hR
  -- away from zero: each height owns an interval of length `s` towards zero
  let J : ℝ → Set ℝ := fun h ↦ if s ≤ h then Set.Ioc (h - s) h else Set.Ico h (h + s)
  have hJmeas : ∀ h ∈ Hf, MeasurableSet (J h) := by
    intro h _; simp only [J]; split_ifs <;> measurability
  have hJvol : ∀ h ∈ Hf, (volume (J h)).toReal = s := by
    intro h _; simp only [J]; split_ifs <;> simp [Real.volume_Ioc, Real.volume_Ico, hs.le]
  have hJsub : ∀ h ∈ Hf, J h ⊆ Set.Icc (-R) R := by
    intro h hh
    have hb := hH h (Finset.mem_filter.mp hh).1
    have hsh := (Finset.mem_filter.mp hh).2
    rw [abs_le] at hb
    simp only [J]; split_ifs with hp
    · intro x hx; simp only [Set.mem_Ioc, Set.mem_Icc] at hx ⊢; constructor <;> linarith
    · have hn : h ≤ -s := by
        rcases le_abs'.mp hsh with h1 | h1
        · linarith
        · exact absurd h1 hp
      intro x hx; simp only [Set.mem_Ico, Set.mem_Icc] at hx ⊢; constructor <;> linarith
  have hJlow : ∀ h ∈ Hf, ∀ x ∈ J h, f h ≤ f x := by
    intro h hh x hx
    have hsh := (Finset.mem_filter.mp hh).2
    have hsq : x ^ 2 ≤ h ^ 2 := by
      simp only [J] at hx; split_ifs at hx with hp
      · simp only [Set.mem_Ioc] at hx; nlinarith
      · have hn : h ≤ -s := by
          rcases le_abs'.mp hsh with h1 | h1
          · linarith
          · exact absurd h1 hp
        simp only [Set.mem_Ico] at hx; nlinarith
    rw [hf]; exact Real.sqrt_le_sqrt (by linarith)
  have hneg : ∀ h ∈ Hf, ¬ s ≤ h → h ≤ -s := by
    intro h hh hp
    rcases le_abs'.mp (Finset.mem_filter.mp hh).2 with h1 | h1
    · exact h1
    · exact absurd h1 hp
  have hJdisj : Set.Pairwise (↑Hf) (Function.onFun Disjoint J) := by
    intro h hh h' hh' hne
    have hsep' := hsep h (Finset.mem_filter.mp hh).1 h' (Finset.mem_filter.mp hh').1 hne
    simp only [Function.onFun, J]
    rw [Set.disjoint_left]
    intro x hx hx'
    split_ifs at hx hx' with p1 p2 p2
    · simp only [Set.mem_Ioc] at hx hx'
      have : |h - h'| < s := by rw [abs_lt]; constructor <;> linarith
      linarith
    · have := hneg h' hh' p2
      simp only [Set.mem_Ioc, Set.mem_Ico] at hx hx'; linarith
    · have := hneg h hh p1
      simp only [Set.mem_Ioc, Set.mem_Ico] at hx hx'; linarith
    · simp only [Set.mem_Ico] at hx hx'
      have : |h - h'| < s := by rw [abs_lt]; constructor <;> linarith
      linarith
  have hint : IntegrableOn f (Set.Icc (-R) R) := hfc.integrableOn_Icc
  have hlow : ∀ h ∈ Hf, s * f h ≤ ∫ x in J h, f x := by
    intro h hh
    have hconst : ∫ _x in J h, f h = s * f h := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hJvol h hh]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by
        simp only [J]; split_ifs <;> simp [Real.volume_Ioc, Real.volume_Ico]))
      (hint.mono_set (hJsub h hh)) (hJmeas h hh) (hJlow h hh)
  have hunion : ∑ h ∈ Hf, ∫ x in J h, f x = ∫ x in ⋃ h ∈ Hf, J h, f x :=
    (integral_biUnion_finset Hf hJmeas hJdisj (fun h hh ↦ hint.mono_set (hJsub h hh))).symm
  have hsub : ∫ x in ⋃ h ∈ Hf, J h, f x ≤ ∫ x in Set.Icc (-R) R, f x :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall (fun x ↦ hf0 x))
      (Filter.Eventually.of_forall (Set.iUnion₂_subset (fun h hh ↦ hJsub h hh)))
  have hdisk : ∫ x in Set.Icc (-R) R, f x = Real.pi * R ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact integral_half_disk R hR
  have hfar : s * ∑ h ∈ Hf, f h ≤ Real.pi * R ^ 2 / 2 := by
    rw [Finset.mul_sum]
    calc ∑ h ∈ Hf, s * f h ≤ ∑ h ∈ Hf, ∫ x in J h, f x := Finset.sum_le_sum hlow
      _ = ∫ x in ⋃ h ∈ Hf, J h, f x := hunion
      _ ≤ ∫ x in Set.Icc (-R) R, f x := hsub
      _ = Real.pi * R ^ 2 / 2 := hdisk
  have hfar' : ∑ h ∈ Hf, f h ≤ Real.pi * R ^ 2 / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  show ∑ h ∈ H, f h ≤ _
  rw [hsplit]
  linarith

/-! ## Counting coset points in a disk along a shortest vector -/

/-- The lattice `L_j`. -/
def InL (M : ℕ) (j : ℤ) (w : ℤ × ℤ) : Prop := (M : ℤ) ∣ w.2 - w.1 * j

/-- The squared length. -/
def nrm (w : ℤ × ℤ) : ℤ := w.1 ^ 2 + w.2 ^ 2

theorem nrm_nonneg (w : ℤ × ℤ) : 0 ≤ nrm w := by unfold nrm; positivity

/-- **A shortest nonzero vector of `L_j` exists.** -/
theorem exists_shortest (M : ℕ) (hM : 0 < M) (j : ℤ) :
    ∃ b : ℤ × ℤ, InL M j b ∧ b ≠ 0 ∧ ∀ w, InL M j w → w ≠ 0 → nrm b ≤ nrm w := by
  classical
  set T : ℤ := (M : ℤ)
  set box : Finset (ℤ × ℤ) := (Finset.Icc (-T) T ×ˢ Finset.Icc (-T) T).filter
    (fun w ↦ InL M j w ∧ w ≠ 0)
  have hmem0 : ((0 : ℤ), T) ∈ box := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩⟩,
      by simp [InL, T], ?_⟩
    intro h; have := congrArg Prod.snd h; simp [T] at this; omega
  obtain ⟨b, hb, hmin⟩ := box.exists_min_image nrm ⟨_, hmem0⟩
  obtain ⟨hbox, hL, hne⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hL, hne, fun w hw hw0 ↦ ?_⟩
  by_cases hin : w ∈ Finset.Icc (-T) T ×ˢ Finset.Icc (-T) T
  · exact hmin w (Finset.mem_filter.mpr ⟨hin, hw, hw0⟩)
  · have h0 := hmin _ hmem0
    have hT : nrm ((0 : ℤ), T) = T ^ 2 := by simp [nrm]
    rw [hT] at h0
    simp only [Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hin
    have : T ^ 2 < nrm w := by
      unfold nrm
      rcases hin with (h | h) | (h | h) <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    linarith

/-- **Pigeonhole**: `L_j` has a nonzero vector with `‖w‖² ≤ 2M + 6√M + 9`. -/
theorem exists_short_vector (M : ℕ) (hM : 1 ≤ M) (j : ℤ) :
    ∃ w : ℤ × ℤ, InL M j w ∧ w ≠ 0 ∧ nrm w ≤ 2 * M + 6 * Nat.sqrt M + 9 := by
  classical
  set A := Nat.sqrt M with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.le_sqrt.mpr (by omega)
  have hAsq : A * A ≤ M := by have := Nat.sqrt_le' M; rw [sq] at this; exact this
  have hAlt : M < (A + 1) * (A + 1) := by
    have := Nat.lt_succ_sqrt' M; rw [sq, Nat.succ_eq_add_one] at this; exact this
  set W := M / A + 1 with hW
  have hMW : M ≤ A * W - 1 + 1 := by
    have := Nat.div_add_mod M A
    have := Nat.mod_lt M (show 0 < A by omega)
    rw [hW, Nat.mul_add, Nat.mul_one]; omega
  let r : ℕ → ℤ := fun a ↦ ((a : ℤ) * j) % (M : ℤ)
  have hMz : (0 : ℤ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr0 : ∀ a, 0 ≤ r a := fun a ↦ Int.emod_nonneg _ hMz.ne'
  have hrM : ∀ a, r a < M := fun a ↦ Int.emod_lt_of_pos _ hMz
  let f : ℕ → ℕ := fun a ↦ (r a).toNat / W
  have hWpos : 0 < W := Nat.succ_pos _
  have h1all : ∀ a, (r a).toNat < M := by
    intro a
    have : ((r a).toNat : ℤ) < M := by rw [Int.toNat_of_nonneg (hr0 a)]; exact hrM a
    exact_mod_cast this
  have hAW : M ≤ A * W := by
    have := Nat.div_add_mod M A
    have := Nat.mod_lt M (show 0 < A by omega)
    rw [hW, Nat.mul_add, Nat.mul_one]; omega
  have hmaps : ∀ a ∈ Finset.range (A + 1), f a ∈ Finset.range A := by
    intro a _
    rw [Finset.mem_range]
    show (r a).toNat / W < A
    rw [Nat.div_lt_iff_lt_mul hWpos]
    exact lt_of_lt_of_le (h1all a) hAW
  obtain ⟨a₁, ha₁, a₂, ha₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  refine ⟨((a₂ : ℤ) - a₁, r a₂ - r a₁), ?_, ?_, ?_⟩
  · simp only [InL]
    have hr : ∀ a : ℕ, (M : ℤ) ∣ r a - (a : ℤ) * j := by
      intro a
      simp only [r]
      rw [Int.emod_def]
      exact ⟨-((a : ℤ) * j / M), by ring⟩
    have h1 := hr a₂
    have h2 := hr a₁
    have e : r a₂ - r a₁ - ((a₂ : ℤ) - a₁) * j = (r a₂ - a₂ * j) - (r a₁ - a₁ * j) := by ring
    rw [e]; exact h1.sub h2
  · intro h
    have := congrArg Prod.fst h
    simp only [Prod.fst_zero] at this
    omega
  · have hb1 := Finset.mem_range.mp ha₁
    have hb2 := Finset.mem_range.mp ha₂
    have hdiff : |r a₂ - r a₁| < W := by
      set x₁ := (r a₁).toNat
      set x₂ := (r a₂).toNat
      have heq' : x₁ / W = x₂ / W := heq
      have e1 := Nat.div_add_mod x₁ W
      have e2 := Nat.div_add_mod x₂ W
      have m1 := Nat.mod_lt x₁ (show 0 < W by omega)
      have m2 := Nat.mod_lt x₂ (show 0 < W by omega)
      rw [heq'] at e1
      have hn : x₁ < x₂ + W ∧ x₂ < x₁ + W := by constructor <;> omega
      have t1 : (x₁ : ℤ) = r a₁ := Int.toNat_of_nonneg (hr0 a₁)
      have t2 : (x₂ : ℤ) = r a₂ := Int.toNat_of_nonneg (hr0 a₂)
      have hn' : (x₁ : ℤ) < x₂ + W ∧ (x₂ : ℤ) < x₁ + W := by
        constructor <;> exact_mod_cast (by omega)
      rw [abs_lt]; constructor <;> linarith [hn'.1, hn'.2]
    have hWle : W ≤ A + 3 := by
      rw [hW]
      have : M / A ≤ A + 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
      omega
    unfold nrm
    simp only
    have ha : ((a₂ : ℤ) - a₁) ^ 2 ≤ (A : ℤ) ^ 2 := by
      have : |(a₂ : ℤ) - a₁| ≤ A := by rw [abs_le]; constructor <;> omega
      nlinarith [abs_nonneg ((a₂ : ℤ) - a₁), sq_abs ((a₂ : ℤ) - a₁)]
    have hy : (r a₂ - r a₁) ^ 2 ≤ ((A : ℤ) + 3) ^ 2 := by
      have : |r a₂ - r a₁| ≤ (A : ℤ) + 3 := by
        have : (W : ℤ) ≤ A + 3 := by exact_mod_cast hWle
        linarith
      nlinarith [abs_nonneg (r a₂ - r a₁), sq_abs (r a₂ - r a₁)]
    have hAM : (A : ℤ) * A ≤ M := by exact_mod_cast hAsq
    nlinarith

/-- The points of the coset `{(a, y) : y ≡ a·j + c (mod M)}` in the disk of radius `R`. -/
noncomputable def diskPts (M : ℕ) (j c : ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter
    (fun w ↦ (M : ℤ) ∣ w.2 - (w.1 * j + c) ∧ nrm w ≤ (R : ℤ) ^ 2)

/-- **Coset points in a disk, counted along a shortest vector** `b` of `L_j`:
at most `πR²/M + 6R/|b| + 2R|b|/M + 1`. -/
theorem card_diskPts_le (M : ℕ) (hM : 0 < M) (j c : ℤ) (R : ℕ) (b : ℤ × ℤ)
    (hbL : InL M j b) (hb0 : b ≠ 0) (hbmin : ∀ w, InL M j w → w ≠ 0 → nrm b ≤ nrm w) :
    ((diskPts M j c R).card : ℝ) ≤ Real.pi * (R : ℝ) ^ 2 / M +
      6 * R / Real.sqrt (nrm b : ℝ) + 2 * R * Real.sqrt (nrm b : ℝ) / M + 1 := by
  classical
  set P := diskPts M j c R with hPdef
  have hnb : (0 : ℝ) < (nrm b : ℝ) := by
    have : 0 < nrm b := by
      unfold nrm
      rcases b with ⟨p, q⟩
      have : p ≠ 0 ∨ q ≠ 0 := by
        by_contra h; simp only [not_or, not_not] at h; exact hb0 (by simp [h.1, h.2])
      rcases this with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    exact_mod_cast this
  set lam := Real.sqrt (nrm b : ℝ) with hlamdef
  have hlam : 0 < lam := Real.sqrt_pos.mpr hnb
  have hlam2 : lam ^ 2 = (nrm b : ℝ) := Real.sq_sqrt hnb.le
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set p := b.1
  set q := b.2
  let cr : ℤ × ℤ → ℤ := fun w ↦ p * w.2 - q * w.1
  let tt : ℤ × ℤ → ℝ := fun w ↦ ((p * w.1 + q * w.2 : ℤ) : ℝ) / lam
  have hid : ∀ w : ℤ × ℤ, tt w ^ 2 + ((cr w : ℝ) / lam) ^ 2 = (nrm w : ℝ) := by
    intro w
    have hb2 : (nrm b : ℝ) = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by simp [nrm, p, q]
    have hpq : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by rw [← hb2]; exact hnb.ne'
    simp only [tt, cr, nrm]
    push_cast
    rw [div_pow, div_pow, ← add_div, hlam2, hb2, div_eq_iff hpq]
    ring
  have hlin_t : ∀ w w' : ℤ × ℤ, tt (w - w') = tt w - tt w' := by
    intro w w'; simp only [tt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have hlin_c : ∀ w w' : ℤ × ℤ, cr (w - w') = cr w - cr w' := by
    intro w w'; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have hmemP : ∀ w ∈ P, (M : ℤ) ∣ w.2 - (w.1 * j + c) ∧ nrm w ≤ (R : ℤ) ^ 2 :=
    fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hdiffL : ∀ w ∈ P, ∀ w' ∈ P, InL M j (w - w') := by
    intro w hw w' hw'
    have h1 := (hmemP w hw).1
    have h2 := (hmemP w' hw').1
    simp only [InL, Prod.fst_sub, Prod.snd_sub]
    have e : w.2 - w'.2 - (w.1 - w'.1) * j = (w.2 - (w.1 * j + c)) - (w'.2 - (w'.1 * j + c)) := by
      ring
    rw [e]; exact h1.sub h2
  have hcrM : ∀ w ∈ P, ∀ w' ∈ P, (M : ℤ) ∣ cr w - cr w' := by
    intro w hw w' hw'
    have := cross_dvd M j c p q w.1 w.2 w'.1 w'.2 (by simpa [InL, p, q] using hbL)
      (hmemP w hw).1 (hmemP w' hw').1
    simp only [cr]
    have e : p * w.2 - q * w.1 - (p * w'.2 - q * w'.1) = p * (w.2 - w'.2) - q * (w.1 - w'.1) := by
      ring
    rw [e]; exact this
  have hnrmR : ∀ w ∈ P, (nrm w : ℝ) ≤ (R : ℝ) ^ 2 := by
    intro w hw; exact_mod_cast (hmemP w hw).2
  -- the lines
  set Γ := P.image cr with hΓ
  have hcard : P.card = ∑ γ ∈ Γ, (P.filter (fun w ↦ cr w = γ)).card :=
    Finset.card_eq_sum_card_image cr P
  have hgroup : ∀ γ ∈ Γ, ((P.filter (fun w ↦ cr w = γ)).card : ℝ) ≤
      2 * Real.sqrt ((R : ℝ) ^ 2 - ((γ : ℝ) / lam) ^ 2) / lam + 1 := by
    intro γ _
    set G := P.filter (fun w ↦ cr w = γ)
    have hG : ∀ w ∈ G, w ∈ P ∧ cr w = γ := fun w hw ↦ Finset.mem_filter.mp hw
    have hinj : Set.InjOn tt G := by
      intro w hw w' hw' h
      have hz : nrm (w - w') = 0 := by
        have hi := hid (w - w')
        rw [hlin_t, hlin_c, h, (hG w hw).2, (hG w' hw').2] at hi
        simp at hi
        exact_mod_cast hi.symm
      have := nrm_nonneg (w - w')
      unfold nrm at hz
      have h1 : (w - w').1 = 0 := by nlinarith [sq_nonneg (w - w').1, sq_nonneg (w - w').2]
      have h2 : (w - w').2 = 0 := by nlinarith [sq_nonneg (w - w').1, sq_nonneg (w - w').2]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    have hc := card_le_of_separated (G.image tt)
      (Real.sqrt ((R : ℝ) ^ 2 - ((γ : ℝ) / lam) ^ 2)) lam hlam (Real.sqrt_nonneg _)
      (by
        intro t ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
        apply Real.abs_le_sqrt
        have := hid w
        rw [(hG w hw).2] at this
        have := hnrmR w (hG w hw).1
        nlinarith)
      (by
        intro t ht t' ht' hne
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp ht'
        have hwne : w - w' ≠ 0 := by
          intro h; apply hne; rw [sub_eq_zero.mp h]
        have hmin := hbmin (w - w') (hdiffL w (hG w hw).1 w' (hG w' hw').1) hwne
        have hi := hid (w - w')
        rw [hlin_t, hlin_c, (hG w hw).2, (hG w' hw').2] at hi
        simp only [sub_self, Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hi
        have hmR : (nrm b : ℝ) ≤ (nrm (w - w') : ℝ) := by exact_mod_cast hmin
        rw [← hlam2, ← hi] at hmR
        have h2 : lam ^ 2 ≤ |tt w - tt w'| ^ 2 := by rw [sq_abs]; exact hmR
        exact (sq_le_sq₀ hlam.le (abs_nonneg _)).mp h2)
    rw [Finset.card_image_of_injOn hinj] at hc
    exact hc
  -- the heights of the lines
  let hgt : ℤ → ℝ := fun γ ↦ (γ : ℝ) / lam
  have hinjH : Set.InjOn hgt Γ := by
    intro γ _ γ' _ h
    simp only [hgt] at h
    have := (div_left_inj₀ hlam.ne').mp h
    exact_mod_cast this
  set Hs := Γ.image hgt
  have hHsR : ∀ h ∈ Hs, |h| ≤ R := by
    intro h hh
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
    have hi := hid w
    have hn := hnrmR w hw
    have hsq : (hgt (cr w)) ^ 2 ≤ (R : ℝ) ^ 2 := by
      simp only [hgt]; nlinarith [sq_nonneg (tt w)]
    have := Real.abs_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hHsep : ∀ h ∈ Hs, ∀ h' ∈ Hs, h ≠ h' → (M : ℝ) / lam ≤ |h - h'| := by
    intro h hh h' hh' hne
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hh'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hγ'
    have hne' : cr w - cr w' ≠ 0 := by
      intro h0; apply hne; simp only [hgt]; rw [sub_eq_zero.mp h0]
    obtain ⟨k, hk⟩ := hcrM w hw w' hw'
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hne' hk
    have hge : (M : ℤ) ≤ |cr w - cr w'| := by
      rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hM)]
      have := Int.one_le_abs hk0
      nlinarith
    have hgeR : (M : ℝ) ≤ |((cr w : ℤ) : ℝ) - ((cr w' : ℤ) : ℝ)| := by
      have : ((M : ℤ) : ℝ) ≤ ((|cr w - cr w'| : ℤ) : ℝ) := by exact_mod_cast hge
      push_cast at this; exact this
    simp only [hgt]
    rw [← sub_div, abs_div, abs_of_pos hlam]
    exact div_le_div_of_nonneg_right hgeR hlam.le
  have hsum : ∑ γ ∈ Γ, Real.sqrt ((R : ℝ) ^ 2 - ((γ : ℝ) / lam) ^ 2) =
      ∑ h ∈ Hs, Real.sqrt ((R : ℝ) ^ 2 - h ^ 2) :=
    (Finset.sum_image (f := fun h ↦ Real.sqrt ((R : ℝ) ^ 2 - h ^ 2)) hinjH).symm
  have hs : 0 < (M : ℝ) / lam := div_pos hMR hlam
  have hchord := sum_chords_le (R : ℝ) ((M : ℝ) / lam) (by positivity) hs Hs hHsR hHsep
  have hlines := card_le_of_separated Hs (R : ℝ) ((M : ℝ) / lam) hs (by positivity) hHsR hHsep
  have hΓc : (Γ.card : ℝ) = Hs.card := by rw [Finset.card_image_of_injOn hinjH]
  have htotal : (P.card : ℝ) ≤ ∑ γ ∈ Γ,
      (2 * Real.sqrt ((R : ℝ) ^ 2 - ((γ : ℝ) / lam) ^ 2) / lam + 1) := by
    rw [hcard]; push_cast; exact Finset.sum_le_sum hgroup
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum, Finset.sum_const,
    nsmul_eq_mul, mul_one, hΓc] at htotal
  have e1 : Real.pi * (R : ℝ) ^ 2 / (2 * ((M : ℝ) / lam)) = Real.pi * (R : ℝ) ^ 2 * lam /
    (2 * M) := by
    field_simp
  have e2 : 2 * (R : ℝ) / ((M : ℝ) / lam) = 2 * R * lam / M := by field_simp
  rw [e1] at hchord
  rw [e2] at hlines
  calc (P.card : ℝ) ≤ 2 * (∑ h ∈ Hs, Real.sqrt ((R : ℝ) ^ 2 - h ^ 2)) / lam + Hs.card := htotal
    _ ≤ 2 * (Real.pi * (R : ℝ) ^ 2 * lam / (2 * M) + 3 * R) / lam + (2 * R * lam / M + 1) := by
        gcongr
    _ = Real.pi * (R : ℝ) ^ 2 / M + 6 * R / lam + 2 * R * lam / M + 1 := by
        field_simp; ring

#verify_clean card_le_of_separated
#verify_clean cross_dvd
#verify_clean sum_chords_le
#verify_clean exists_shortest
#verify_clean exists_short_vector
#verify_clean card_diskPts_le

end FormalRV.Shor.EkeraHastad.Lattice2D
