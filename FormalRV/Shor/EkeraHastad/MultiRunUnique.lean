import FormalRV.Shor.EkeraHastad.MultiRun
import FormalRV.Shor.EkeraHastad.Normalization
import FormalRV.Shor.EkeraHastad.NonzeroSuccess
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Good ideal samples leave one candidate

`MultiRun.EkeraEnumeration` names as a premise that the candidates of `s + 1` good samples are few. On
the ideal Ekerå–Håstad distribution this module proves it, with no lattice. The first register's word `j`
is uniform (`sum_k_ehProb`). A wrong candidate `d' = d + D` compatible with a sample good for `d` forces
`Dj` within `2A` of zero modulo `2^{ℓ+m}`, which at most `4A + 2^m` words do (`card_near_le`). So one sample
keeps a given wrong candidate with probability at most `q = (4A + 2^m)/2^{ℓ+m}` (`wrong_pair_mass_le`), `n`
independent samples with probability at most `q^n`, and all of the fewer than `2^m` wrong candidates with
probability at most `2^m·q^n` (`wrong_candidate_mass_le`). This is a statement about the ideal
distribution; how quickly the unique candidate is found (Ekerå's lattice reduction) stays the premise.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.MultiRun

open scoped BigOperators
open Classical
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.NonzeroSuccess (ehProb_nonneg)
open FormalRV.Shor.EkeraHastad.TailBound (arg)
open FormalRV.Shor.EkeraHastad.Normalization (sum_k_fibre)

/-- **The first register's word is uniform.** -/
theorem sum_k_ehProb (ℓ m d j : ℕ) (hd : d < 2 ^ m) :
    ∑ k ∈ Finset.range (2 ^ ℓ), ehProb ℓ m d j k = 1 / (2 : ℝ) ^ (ℓ + m) := by
  unfold ehProb
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun e _ ↦ sum_k_fibre ℓ m d j e,
    ← Finset.mul_sum, FormalRV.CFS.EkeraLemma7.ehTtot ℓ m d hd]
  rw [← pow_add]
  have hpos : (2 : ℝ) ^ (2 * (2 * ℓ + m)) ≠ 0 := by positivity
  have hpos2 : (2 : ℝ) ^ (ℓ + m) ≠ 0 := by positivity
  have e : 2 * (2 * ℓ + m) = (ℓ + (2 * ℓ + m)) + (ℓ + m) := by ring
  rw [e, pow_add]
  field_simp

/-- **Few words bring `Dj` near zero.** For a nonzero `D` shorter than `2^m`, at most `2B + 2^m`
words `j` below `2^{ℓ+m}` have `Dj` within `B` of a multiple of `2^{ℓ+m}`. -/
theorem card_near_le (ℓ m B : ℕ) (D : ℤ) (hD0 : D ≠ 0) (hD : |D| < 2 ^ m) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (2 ^ (ℓ + m)))
    (h : ∀ j ∈ S, ∃ t : ℤ, |t| < B ∧ (2 ^ (ℓ + m) : ℤ) ∣ D * j - t) :
    (S.card : ℝ) ≤ 2 * B + 2 ^ m := by
  obtain ⟨v, o, hoo, hvo⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hD0)
  have hoo0 : 0 < o := hoo.pos
  have hvm : v < m := by
    have h1 : D.natAbs < 2 ^ m := by
      have := Int.natCast_natAbs D ▸ hD
      exact_mod_cast this
    have h2 : 2 ^ v ≤ D.natAbs := by rw [hvo]; exact Nat.le_mul_of_pos_right _ hoo0
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h2.trans_lt h1)
  have hv : v ≤ ℓ + m := by omega
  set r : ℕ := 2 ^ v with hr
  have hr0 : 0 < r := Nat.two_pow_pos _
  have hdvdD : (r : ℤ) ∣ D := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hvo]
    exact Dvd.intro _ rfl
  have hdvdM : (r : ℤ) ∣ (2 ^ (ℓ + m) : ℤ) := by
    rw [hr]; push_cast
    exact pow_dvd_pow _ hv
  choose! t ht1 ht2 using h
  let T : Finset ℤ := (Finset.Ioc (-(B : ℤ)) B).filter fun z ↦ (r : ℤ) ∣ z
  have hmaps : ∀ j ∈ S, t j ∈ T := by
    intro j hj
    have hlt := abs_lt.mp (ht1 j hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt.1, hlt.2.le⟩, ?_⟩
    have h1 := hdvdM.trans (ht2 j hj)
    have h2 : (r : ℤ) ∣ D * j := hdvdD.mul_right _
    have := dvd_sub h2 h1
    simp at this
    exact this
  have hfib : ∀ b ∈ T, (S.filter fun j ↦ t j = b).card ≤ r := by
    intro b _
    set M' : ℕ := 2 ^ (ℓ + m - v) with hM'
    have hM'0 : 0 < M' := Nat.two_pow_pos _
    have hMM : 2 ^ (ℓ + m) = r * M' := by
      rw [hr, hM', ← pow_add]
      congr 1
      omega
    have hcard : (S.filter fun j ↦ t j = b).card ≤ (Finset.range r).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ j / M') ?_ ?_
      · intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjl := Finset.mem_range.mp (hS hjS)
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        rw [Nat.div_lt_iff_lt_mul hM'0]
        rwa [hMM] at hjl
      · intro a ha a' ha' heq
        have ha1 := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have ha2 := Finset.mem_filter.mp (Finset.mem_coe.mp ha')
        have hd1 := ht2 a ha1.1
        have hd2 := ht2 a' ha2.1
        rw [ha1.2] at hd1
        rw [ha2.2] at hd2
        have hd := dvd_sub hd1 hd2
        have hcalc : D * a - b - (D * a' - b) = D * ((a : ℤ) - a') := by ring
        rw [hcalc] at hd
        -- `2^{ℓ+m} ∣ D Δ` with `D = ±2^v o` gives `M' ∣ Δ`
        have hna : (r * M') ∣ D.natAbs * ((a : ℤ) - a').natAbs := by
          rw [← hMM]
          have := Int.natAbs_dvd_natAbs.mpr hd
          rw [Int.natAbs_mul] at this
          simpa using! this
        rw [hvo, mul_assoc] at hna
        have hna2 : M' ∣ o * ((a : ℤ) - a').natAbs :=
          Nat.dvd_of_mul_dvd_mul_left hr0 hna
        have hcop : Nat.Coprime M' o := by
          rw [hM']
          exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hoo)
        have hΔ : M' ∣ ((a : ℤ) - a').natAbs := hcop.dvd_of_dvd_mul_left hna2
        have hΔz : (M' : ℤ) ∣ (a : ℤ) - a' := Int.natCast_dvd.mpr hΔ
        have hmodeq : a % M' = a' % M' := by
          have h' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hΔz)
          exact_mod_cast h'
        have e1 := Nat.div_add_mod a M'
        have e2 := Nat.div_add_mod a' M'
        have heq' : a / M' = a' / M' := heq
        rw [heq', hmodeq] at e1
        omega
    simpa using! hcard
  have hcardS := Finset.card_le_mul_card_image_of_maps_to hmaps r hfib
  have hTcard : (T.card : ℝ) ≤ 2 * (B : ℝ) / r + 1 := by
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
    have hc : (T.card : ℤ) = max (⌊((B : ℤ) : ℚ) / (((r : ℤ) : ℚ))⌋ -
        ⌊((-(B : ℤ) : ℤ) : ℚ) / (((r : ℤ) : ℚ))⌋) 0 :=
      Int.Ioc_filter_dvd_card (-(B : ℤ)) (B : ℤ) (r := (r : ℤ)) (by exact_mod_cast hr0)
    have hf1 : ((⌊((B : ℤ) : ℚ) / (((r : ℤ) : ℚ))⌋ : ℤ) : ℚ) ≤ (B : ℚ) / r := by
      have := Int.floor_le (((B : ℤ) : ℚ) / (((r : ℤ) : ℚ)))
      simpa using! this
    have hf2 : -(B : ℚ) / r - 1 < ((⌊((-(B : ℤ) : ℤ) : ℚ) / (((r : ℤ) : ℚ))⌋ : ℤ) : ℚ) := by
      simp
    have hq : (T.card : ℚ) ≤ 2 * (B : ℚ) / r + 1 := by
      have hcq : (T.card : ℚ) = ((T.card : ℤ) : ℚ) := by push_cast; rfl
      rw [hcq, hc]
      push_cast
      refine max_le ?_ (by positivity)
      have : 2 * (B : ℚ) / r = (B : ℚ) / r - (-(B : ℚ) / r) := by ring
      rw [this]
      push_cast at hf1 hf2
      linarith
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hq'
    exact hq'
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrm : (r : ℝ) ≤ 2 ^ m := by
    rw [hr]; push_cast
    exact pow_le_pow_right₀ (by norm_num) hvm.le
  calc (S.card : ℝ) ≤ r * T.card := by exact_mod_cast hcardS
    _ ≤ r * (2 * (B : ℝ) / r + 1) := mul_le_mul_of_nonneg_left hTcard hrR.le
    _ = 2 * B + r := by field_simp
    _ ≤ 2 * B + 2 ^ m := by linarith

/-- The chance that one sample keeps a given wrong candidate. -/
noncomputable def keepBound (ℓ m A : ℕ) : ℝ :=
  (4 * (A : ℝ) + 2 ^ m) / (2 : ℝ) ^ (ℓ + m)

/-- **One ideal sample good for `d` keeps a given wrong candidate with probability at most
`keepBound`.** -/
theorem wrong_pair_mass_le (ℓ m A d d' : ℕ) (hd : d < 2 ^ m) (hd' : d' < 2 ^ m) (hne : d' ≠ d) :
    (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      if Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k) then ehProb ℓ m d j k else 0) ≤
      keepBound ℓ m A := by
  set D : ℤ := (d' : ℤ) - d with hDdef
  have hD0 : D ≠ 0 := by rw [hDdef]; omega
  have hD : |D| < 2 ^ m := by
    rw [abs_lt, hDdef]
    have h1 : (d : ℤ) < 2 ^ m := by exact_mod_cast hd
    have h2 : (d' : ℤ) < 2 ^ m := by exact_mod_cast hd'
    constructor <;> omega
  let S : Finset ℕ := (Finset.range (2 ^ (ℓ + m))).filter fun j ↦
    ∃ k, Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k)
  have hnear : ∀ j ∈ S, ∃ t : ℤ, |t| < ((2 * A : ℕ) : ℤ) ∧ (2 ^ (ℓ + m) : ℤ) ∣ D * j - t := by
    intro j hj
    obtain ⟨k, h1, h2⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨arg ℓ m d' j k - arg ℓ m d j k, ?_, ?_⟩
    · have h1' := abs_lt.mp h1
      have h2' := abs_lt.mp h2
      rw [abs_lt]
      push_cast
      constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
    · have e1 := FormalRV.Shor.EkeraHastad.TailBound.arg_dvd ℓ m d j k
      have e2 := FormalRV.Shor.EkeraHastad.TailBound.arg_dvd ℓ m d' j k
      have hc : D * j - (arg ℓ m d' j k - arg ℓ m d j k) =
          ((d' : ℤ) * j + 2 ^ m * k - arg ℓ m d' j k) - ((d : ℤ) * j + 2 ^ m * k - arg ℓ m d j k) := by
        rw [hDdef]; ring
      rw [hc]
      exact dvd_sub e2 e1
  have hcard := card_near_le ℓ m (2 * A) D hD0 hD S (Finset.filter_subset _ _) hnear
  have hstep : (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
      if Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k) then ehProb ℓ m d j k else 0) ≤
      ∑ j ∈ S, (1 / (2 : ℝ) ^ (ℓ + m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ (ℓ + m)))
      (fun j ↦ ∃ k, Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k))]
    have hzero : ∑ j ∈ (Finset.range (2 ^ (ℓ + m))).filter (fun j ↦
        ¬ ∃ k, Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k)),
        ∑ k ∈ Finset.range (2 ^ ℓ),
          (if Compatible ℓ m A d (j, k) ∧ Compatible ℓ m A d' (j, k) then ehProb ℓ m d j k else 0)
          = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_
      exact fun hc ↦ (Finset.mem_filter.mp hj).2 ⟨k, hc⟩
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sum_k_ehProb ℓ m d j hd]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ehProb_nonneg _ _ _ _ _
  refine hstep.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold keepBound
  have hM : (0 : ℝ) < (2 : ℝ) ^ (ℓ + m) := by positivity
  rw [mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hM.le
  push_cast at hcard
  linarith

/-- The samples of `n` independent runs. -/
abbrev runSpace (ℓ m n : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (2 ^ (ℓ + m)) ×ˢ Finset.range (2 ^ ℓ)

/-- The probability of `n` independent ideal samples. -/
noncomputable def runWeight (ℓ m d n : ℕ) (f : Fin n → ℕ × ℕ) : ℝ :=
  ∏ i, ehProb ℓ m d (f i).1 (f i).2

/-- **`n` independent ideal samples, all good for `d`, leave another candidate with probability
at most `2^m·keepBound^n`.** -/
theorem wrong_candidate_mass_le (ℓ m A d n : ℕ) (hd : d < 2 ^ m) :
    (∑ f ∈ runSpace ℓ m n, if (∀ i, Compatible ℓ m A d (f i)) ∧
        ∃ d' ∈ candidates ℓ m A (List.ofFn f), d' ≠ d then runWeight ℓ m d n f else 0) ≤
      (2 : ℝ) ^ m * keepBound ℓ m A ^ n := by
  have hw0 : ∀ f, 0 ≤ runWeight ℓ m d n f := fun f ↦
    Finset.prod_nonneg fun i _ ↦ ehProb_nonneg _ _ _ _ _
  -- one wrong candidate
  have hone : ∀ d' ∈ Finset.range (2 ^ m), d' ≠ d →
      (∑ f ∈ runSpace ℓ m n, if ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d' (f i)
        then runWeight ℓ m d n f else 0) ≤ keepBound ℓ m A ^ n := by
    intro d' hd' hne
    have hprod : (∑ f ∈ runSpace ℓ m n, if ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d' (f i)
        then runWeight ℓ m d n f else 0) =
        ∏ _i : Fin n, ∑ s ∈ Finset.range (2 ^ (ℓ + m)) ×ˢ Finset.range (2 ^ ℓ),
          if Compatible ℓ m A d s ∧ Compatible ℓ m A d' s then ehProb ℓ m d s.1 s.2 else 0 := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      unfold runWeight
      by_cases hall : ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d' (f i)
      · rw [ite_eq_left hall]
        exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left (hall i)).symm
      · rw [ite_eq_right hall]
        obtain ⟨i, hi⟩ := not_forall.mp hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hs : (∑ s ∈ Finset.range (2 ^ (ℓ + m)) ×ˢ Finset.range (2 ^ ℓ),
        if Compatible ℓ m A d s ∧ Compatible ℓ m A d' s then ehProb ℓ m d s.1 s.2 else 0) ≤
        keepBound ℓ m A := by
      rw [Finset.sum_product]
      exact wrong_pair_mass_le ℓ m A d d' hd (Finset.mem_range.mp hd') hne
    refine pow_le_pow_left₀ ?_ hs n
    exact Finset.sum_nonneg fun s _ ↦ by
      split_ifs
      · exact ehProb_nonneg _ _ _ _ _
      · exact le_rfl
  -- the union
  have hunion : ∀ f ∈ runSpace ℓ m n,
      (if (∀ i, Compatible ℓ m A d (f i)) ∧ ∃ d' ∈ candidates ℓ m A (List.ofFn f), d' ≠ d
        then runWeight ℓ m d n f else 0) ≤
      ∑ d' ∈ (Finset.range (2 ^ m)).erase d,
        if ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d' (f i)
        then runWeight ℓ m d n f else 0 := by
    intro f _
    split_ifs with hE
    · obtain ⟨hgood, d', hmem, hne⟩ := hE
      obtain ⟨hr, hcomp⟩ := Finset.mem_filter.mp hmem
      have hd'mem : d' ∈ (Finset.range (2 ^ m)).erase d := Finset.mem_erase.mpr ⟨hne, hr⟩
      have hall : ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d' (f i) := fun i ↦
        ⟨hgood i, hcomp _ ((List.mem_ofFn' f (f i)).mpr ⟨i, rfl⟩)⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun d'' ↦
        if ∀ i, Compatible ℓ m A d (f i) ∧ Compatible ℓ m A d'' (f i)
        then runWeight ℓ m d n f else 0) (fun _ _ ↦ by
          dsimp only
          split_ifs
          · exact hw0 f
          · exact le_rfl) hd'mem)
      dsimp only
      rw [ite_eq_left hall]
    · exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs
        · exact hw0 f
        · exact le_rfl
  refine (Finset.sum_le_sum hunion).trans ?_
  rw [Finset.sum_comm]
  have hq0 : 0 ≤ keepBound ℓ m A ^ n := by unfold keepBound; positivity
  calc _ ≤ ∑ _d' ∈ (Finset.range (2 ^ m)).erase d, keepBound ℓ m A ^ n :=
        Finset.sum_le_sum fun d' hd' ↦ hone d' (Finset.mem_of_mem_erase hd')
          (Finset.ne_of_mem_erase hd')
    _ ≤ (2 : ℝ) ^ m * keepBound ℓ m A ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hq0
        have : ((Finset.range (2 ^ m)).erase d).card ≤ 2 ^ m :=
          (Finset.card_erase_le).trans (by rw [Finset.card_range])
        exact_mod_cast this

#verify_clean sum_k_ehProb
#verify_clean card_near_le
#verify_clean wrong_pair_mass_le
#verify_clean wrong_candidate_mass_le

end FormalRV.Shor.EkeraHastad.MultiRun
