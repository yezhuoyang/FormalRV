/-
  FormalRV.Audit.GidneyEkera2021.EHResourceReindex — the abstract good-pair weighted-reindex bound (STEP 3 crux).

  For any two normalized states φ, ψ on the joint control+data register, and any bounded weight `c` over the HIGH
  control register `Fin(2^(ℓ+m))`, the c-weighted difference of the good-pair marginals `goodMarginal` is bounded
  by `2·pmDist φ ψ`.  This is the reduction that discharges `hdevL1` for the resource separating capstone:
  the weight `c` on high indices `x` pushes forward to a weight `gWeight` on JOINT indices `z` supported on the
  injective image `x ↦ x·2^b + kPair x`; then `prob_success_weighted_diff_le_two_dist` gives `≤ 2·pmDist`.

  Abstract in φ, ψ, eB — no circuit expressions here; the concrete resource states are plugged in downstream.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldIdealComposedWeld
import FormalRV.Shor.GidneyInPlace.Deviation.Proof.E2SuccessDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceReindex

open FormalRV.Framework (basis_vector)
open FormalRV.SQIRPort (prob_partial_meas prob_partial_meas_nonneg)
open FormalRV.SQIRPort.ApproxTransfer (prob_partial_meas_basis_eq sum_jointIdx_eq jointIdx)
open FormalRV.Shor.Approx (pmDist pmNorm pmNorm_sq pmNorm_nonneg)
open FormalRV.Shor.GidneyInPlace.E2SuccessDeviation (prob_success_weighted_diff_le_two_dist)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting mem_goodOutcomes_lt kPair_lt_of_mem_goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)

/-- The good-pair marginal of a state `Θ` at a HIGH control `x`: the Born probability of measuring the joint
    control outcome `(x, kPair x)` (joint index `x·2^b + kPair x`), zero off the good set. -/
noncomputable def goodMarginal (S : EHWeldSetting) (a b eB : Nat)
    (Θ : Matrix (Fin (2 ^ ((a + b) + eB))) (Fin 1) ℂ) (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    prob_partial_meas (basis_vector (2 ^ (a + b)) ((x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ))) Θ
  else 0

/-- The pushforward weight on JOINT control indices `z`: sums the high weights `c x` over good `x` whose joint
    index `x·2^b + kPair x` equals `z`.  On the injective good image this is a single `c x`, else `0`. -/
noncomputable def gWeight (S : EHWeldSetting) (a b : Nat) (c : Fin (2 ^ (S.ℓ + S.m)) → ℝ)
    (z : Fin (2 ^ (a + b))) : ℝ :=
  ∑ x : Fin (2 ^ (S.ℓ + S.m)),
    if (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d ∧ z.val = (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)
    then c x else 0

/-- For good `x`, the joint index `x·2^b + kPair x` is `< 2^(a+b)` (the control register size). -/
theorem jointVal_lt (S : EHWeldSetting) (a b : Nat) (ha : S.ℓ + S.m ≤ a) (hb : S.ℓ ≤ b)
    (x : Fin (2 ^ (S.ℓ + S.m))) (hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d) :
    (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ) < 2 ^ (a + b) := by
  have hxa : (x : ℕ) < 2 ^ a :=
    lt_of_lt_of_le (mem_goodOutcomes_lt S.ℓ S.m S.d (x : ℕ) hx) (Nat.pow_le_pow_right (by norm_num) ha)
  have hkb : kPair S.ℓ S.m S.d (x : ℕ) < 2 ^ b :=
    lt_of_lt_of_le (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d (x : ℕ) hx) (Nat.pow_le_pow_right (by norm_num) hb)
  calc (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)
      < (x : ℕ) * 2 ^ b + 2 ^ b := by omega
    _ = ((x : ℕ) + 1) * 2 ^ b := by ring
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (a + b) := by rw [pow_add]

/-- The pushforward weight is nonnegative when `c ≥ 0`. -/
theorem gWeight_nonneg (S : EHWeldSetting) (a b : Nat) (c : Fin (2 ^ (S.ℓ + S.m)) → ℝ)
    (hc0 : ∀ x, 0 ≤ c x) (z : Fin (2 ^ (a + b))) : 0 ≤ gWeight S a b c z :=
  Finset.sum_nonneg (fun x _ => by split <;> [exact hc0 x; rfl])

/-- The pushforward weight is `≤ 1` when `0 ≤ c ≤ 1`: for a fixed joint index `z`, at most ONE good `x` maps to
    it (the map `x ↦ x·2^b + kPair x` is injective — recover `x = z / 2^b` since `kPair x < 2^b`). -/
theorem gWeight_le_one (S : EHWeldSetting) (a b : Nat) (hb : S.ℓ ≤ b) (c : Fin (2 ^ (S.ℓ + S.m)) → ℝ)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (z : Fin (2 ^ (a + b))) : gWeight S a b c z ≤ 1 := by
  classical
  rw [gWeight, ← Finset.sum_filter]
  set F := Finset.univ.filter
    (fun x : Fin (2 ^ (S.ℓ + S.m)) =>
      (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d ∧ z.val = (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)) with hF
  have hcard : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx x' hx'
    rw [hF, Finset.mem_filter] at hx hx'
    obtain ⟨_, hxg, hxeq⟩ := hx
    obtain ⟨_, hxg', hxeq'⟩ := hx'
    have hkb : kPair S.ℓ S.m S.d (x : ℕ) < 2 ^ b :=
      lt_of_lt_of_le (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d (x : ℕ) hxg)
        (Nat.pow_le_pow_right (by norm_num) hb)
    have hkb' : kPair S.ℓ S.m S.d (x' : ℕ) < 2 ^ b :=
      lt_of_lt_of_le (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d (x' : ℕ) hxg')
        (Nat.pow_le_pow_right (by norm_num) hb)
    have hdiv : (x : ℕ) = (x' : ℕ) := by
      have e1 : ((x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)) / 2 ^ b = (x : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hkb, Nat.zero_add]
      have e2 : ((x' : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x' : ℕ)) / 2 ^ b = (x' : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hkb', Nat.zero_add]
      rw [← e1, ← e2, ← hxeq, ← hxeq']
    exact Fin.ext hdiv
  calc ∑ x ∈ F, c x ≤ ∑ _x ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hc1 x)
    _ = F.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by exact_mod_cast hcard

/-- **The reindex identity.**  For any state `Θ`, the `c`-weighted sum of good-pair marginals over HIGH indices
    equals the `gWeight`-weighted sum of Born marginals over JOINT indices.  Push `c` forward along
    `x ↦ x·2^b + kPair x`: swap the double sum and collapse the single joint index. -/
theorem weighted_goodMarginal_eq_gWeight_sum (S : EHWeldSetting) (a b eB : Nat)
    (ha : S.ℓ + S.m ≤ a) (hb : S.ℓ ≤ b)
    (Θ : Matrix (Fin (2 ^ ((a + b) + eB))) (Fin 1) ℂ) (c : Fin (2 ^ (S.ℓ + S.m)) → ℝ) :
    (∑ x : Fin (2 ^ (S.ℓ + S.m)), c x * goodMarginal S a b eB Θ x)
      = ∑ z : Fin (2 ^ (a + b)), gWeight S a b c z * prob_partial_meas (basis_vector (2 ^ (a + b)) z.val) Θ := by
  classical
  simp only [gWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hxg : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · set k := (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ) with hk
    have hklt : k < 2 ^ (a + b) := jointVal_lt S a b ha hb x hxg
    rw [goodMarginal, if_pos hxg]
    rw [Finset.sum_eq_single (⟨k, hklt⟩ : Fin (2 ^ (a + b)))]
    · rw [if_pos ⟨hxg, rfl⟩]
    · intro z _ hzne
      rw [if_neg]
      · ring
      · rintro ⟨_, hzeq⟩
        exact hzne (Fin.ext hzeq)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [goodMarginal, if_neg hxg, mul_zero]
    exact (Finset.sum_eq_zero (fun z _ => by rw [if_neg (fun h => hxg h.1), zero_mul])).symm

/-- The total Born probability over ALL joint control indices equals the full-register squared norm. -/
theorem sum_prob_partial_meas_eq_sum_normSq {m eB : Nat}
    (Θ : Matrix (Fin (2 ^ (m + eB))) (Fin 1) ℂ) :
    (∑ z : Fin (2 ^ m), prob_partial_meas (basis_vector (2 ^ m) z.val) Θ)
      = ∑ I : Fin (2 ^ (m + eB)), Complex.normSq (Θ I 0) := by
  have h : (2 ^ m : ℕ) ∣ 2 ^ (m + eB) := pow_dvd_pow 2 (Nat.le_add_right _ _)
  rw [show (∑ z : Fin (2 ^ m), prob_partial_meas (basis_vector (2 ^ m) z.val) Θ)
        = ∑ z : Fin (2 ^ m), ∑ y : Fin (2 ^ (m + eB) / 2 ^ m), Complex.normSq (Θ (jointIdx h z y) 0) from
      Finset.sum_congr rfl (fun z _ => prob_partial_meas_basis_eq Θ z h)]
  exact sum_jointIdx_eq h (fun I => Complex.normSq (Θ I 0))

/-- **hP1/hQ1** — the good-pair marginals sum to `≤ 1` for a normalized state: the good joint indices
    `x ↦ x·2^b + kPair x` are DISTINCT (injective), so their Born probabilities are a sub-sum of the total
    `= pmNorm² ≤ 1`. -/
theorem sum_goodMarginal_le_one (S : EHWeldSetting) (a b eB : Nat)
    (ha : S.ℓ + S.m ≤ a) (hb : S.ℓ ≤ b)
    (Θ : Matrix (Fin (2 ^ ((a + b) + eB))) (Fin 1) ℂ) (hΘ : pmNorm Θ ≤ 1) :
    (∑ x : Fin (2 ^ (S.ℓ + S.m)), goodMarginal S a b eB Θ x) ≤ 1 := by
  classical
  set g : Fin (2 ^ (S.ℓ + S.m)) → Fin (2 ^ (a + b)) :=
    fun x => ⟨((x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)) % 2 ^ (a + b),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ with hg
  set gf := Finset.univ.filter (fun x : Fin (2 ^ (S.ℓ + S.m)) => (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d) with hgf
  have hgval : ∀ x : Fin (2 ^ (S.ℓ + S.m)), (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d →
      (g x).val = (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ) := fun x hx => by
    rw [hg]; exact Nat.mod_eq_of_lt (jointVal_lt S a b ha hb x hx)
  have h1 : (∑ x, goodMarginal S a b eB Θ x)
      = ∑ x ∈ gf, prob_partial_meas (basis_vector (2 ^ (a + b)) (g x).val) Θ := by
    rw [hgf, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [goodMarginal]
    by_cases hxg : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
    · rw [if_pos hxg, if_pos hxg, hgval x hxg]
    · rw [if_neg hxg, if_neg hxg]
  have hinj : ∀ x ∈ gf, ∀ x' ∈ gf, g x = g x' → x = x' := by
    intro x hx x' hx' hgeq
    rw [hgf, Finset.mem_filter] at hx hx'
    have heq : (x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)
        = (x' : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x' : ℕ) := by
      rw [← hgval x hx.2, ← hgval x' hx'.2, hgeq]
    have hkb : kPair S.ℓ S.m S.d (x : ℕ) < 2 ^ b :=
      lt_of_lt_of_le (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d _ hx.2) (Nat.pow_le_pow_right (by norm_num) hb)
    have hkb' : kPair S.ℓ S.m S.d (x' : ℕ) < 2 ^ b :=
      lt_of_lt_of_le (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d _ hx'.2) (Nat.pow_le_pow_right (by norm_num) hb)
    apply Fin.ext
    have e1 : ((x : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x : ℕ)) / 2 ^ b = (x : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hkb, Nat.zero_add]
    have e2 : ((x' : ℕ) * 2 ^ b + kPair S.ℓ S.m S.d (x' : ℕ)) / 2 ^ b = (x' : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hkb', Nat.zero_add]
    rw [← e1, ← e2, heq]
  rw [h1]
  calc ∑ x ∈ gf, prob_partial_meas (basis_vector (2 ^ (a + b)) (g x).val) Θ
      = ∑ z ∈ gf.image g, prob_partial_meas (basis_vector (2 ^ (a + b)) z.val) Θ := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ z : Fin (2 ^ (a + b)), prob_partial_meas (basis_vector (2 ^ (a + b)) z.val) Θ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun z _ _ => prob_partial_meas_nonneg _ _)
    _ = ∑ I : Fin (2 ^ ((a + b) + eB)), Complex.normSq (Θ I 0) := sum_prob_partial_meas_eq_sum_normSq Θ
    _ = (pmNorm Θ) ^ 2 := (pmNorm_sq Θ).symm
    _ ≤ 1 := by nlinarith [pmNorm_nonneg Θ, hΘ]

/-- **★★★ STEP-3 crux — the good-pair weighted difference is `≤ 2·pmDist`.**  Discharges the `hwt` obligation
    of `resource_multiSeparating_success_ge_of_weighted` (and, via `sum_abs_le_two_of_weighted`, `hdevL1`). -/
theorem good_weighted_diff_le_two_pmDist (S : EHWeldSetting) (a b eB : Nat)
    (ha : S.ℓ + S.m ≤ a) (hb : S.ℓ ≤ b)
    (φ ψ : Matrix (Fin (2 ^ ((a + b) + eB))) (Fin 1) ℂ) (hφ : pmNorm φ ≤ 1) (hψ : pmNorm ψ ≤ 1)
    (c : Fin (2 ^ (S.ℓ + S.m)) → ℝ) (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) :
    |(∑ x : Fin (2 ^ (S.ℓ + S.m)), c x * (goodMarginal S a b eB φ x - goodMarginal S a b eB ψ x))|
      ≤ 2 * pmDist φ ψ := by
  have hdvd : (2 ^ (a + b) : ℕ) ∣ (2 ^ ((a + b) + eB) : ℕ) := pow_dvd_pow 2 (Nat.le_add_right _ _)
  have hmul : ∀ x : Fin (2 ^ (S.ℓ + S.m)),
      c x * (goodMarginal S a b eB φ x - goodMarginal S a b eB ψ x)
        = c x * goodMarginal S a b eB φ x - c x * goodMarginal S a b eB ψ x := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => hmul x), Finset.sum_sub_distrib,
      weighted_goodMarginal_eq_gWeight_sum S a b eB ha hb φ c,
      weighted_goodMarginal_eq_gWeight_sum S a b eB ha hb ψ c]
  exact prob_success_weighted_diff_le_two_dist hdvd (gWeight S a b c)
    (gWeight_nonneg S a b c hc0) (gWeight_le_one S a b hb c hc0 hc1) φ ψ hφ hψ

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.jointVal_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.gWeight_le_one
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.weighted_goodMarginal_eq_gWeight_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.sum_prob_partial_meas_eq_sum_normSq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.sum_goodMarginal_le_one
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceReindex.good_weighted_diff_le_two_pmDist

end FormalRV.Audit.GidneyEkera2021.EHResourceReindex
