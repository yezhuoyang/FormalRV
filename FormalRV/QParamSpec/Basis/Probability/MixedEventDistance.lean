import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.QParamSpec.Basis.RecordMixture
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamSpec.Basis.ForgetMix

/-!
# Convex event-error transport for density-matrix mixtures

This module transports event-probability error bounds through convex mixtures, for the existing
density-matrix event meaning and the exact record mixture used by coherent measured release. All
branches use the same event and the same weights (`diagonal_mixture_error`, `pure_mixture_error`), and the
parsed `Pr[predicate]` meaning is linear (`eventProb_add`, `eventProb_smul`) and obeys the same transport
(`eventProb_mixture_error`). For the release mixture, `normalized_mix_eq_sum`,
`record_mix_eventProb_error`, `forgetRest_normalized_mix`, `flipBy_born_error`, `record_mix_born_error`
and `record_mix_isometry_error` give the bounds. The record mixture remains a density matrix; no pure
superposition replaces its branches.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisMixedEventDistance

open scoped BigOperators
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Basis
open FormalRV.QParamSpec.BasisPureEventDistance

private theorem weighted_error {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (ε : ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (he : ∀ a ∈ s, |p a - q a| ≤ ε) :
    |(∑ a ∈ s, w a * p a) - ∑ a ∈ s, w a * q a| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a ∈ s, |w a * (p a - q a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ s, w a * |p a - q a| := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [abs_mul, abs_of_nonneg (hw a ha)]
    _ ≤ ∑ a ∈ s, w a * ε :=
      Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (he a ha) (hw a ha)
    _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

private theorem diagonal_weighted_sum {ι : Type*} {n : Nat} (s : Finset ι)
    (w : ι → ℝ) (ρ : ι → Matrix (Fin n) (Fin n) ℂ) (event : Finset (Fin n)) :
    (∑ i ∈ event, ((∑ a ∈ s, (w a : ℂ) • ρ a) i i).re) =
      ∑ a ∈ s, w a * ∑ i ∈ event, (ρ a i i).re := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.mul_sum _ _ _).symm

private theorem pure_diagonal {n : Nat} (ψ : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    ((ψ * ψ.conjTranspose) i i).re = Complex.normSq (ψ i 0) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- A common convex mixture preserves a bound for the same diagonal event in every branch. -/
theorem diagonal_mixture_error {ι : Type*} {n : Nat} (s : Finset ι) (w : ι → ℝ)
    (ρ σ : ι → Matrix (Fin n) (Fin n) ℂ) (event : Finset (Fin n)) (ε : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (he : ∀ a ∈ s,
      |(∑ i ∈ event, (ρ a i i).re) - ∑ i ∈ event, (σ a i i).re| ≤ ε) :
    |(∑ i ∈ event, ((∑ a ∈ s, (w a : ℂ) • ρ a) i i).re) -
      ∑ i ∈ event, ((∑ a ∈ s, (w a : ℂ) • σ a) i i).re| ≤ ε := by
  rw [diagonal_weighted_sum, diagonal_weighted_sum]
  exact weighted_error s w _ _ ε hw hs he

/-- The pure-state perturbation estimate extends to an actual convex density-matrix mixture. -/
theorem pure_mixture_error {ι : Type*} {n : Nat} (s : Finset ι) (w : ι → ℝ)
    (ψ φ : ι → Matrix (Fin n) (Fin 1) ℂ) (event : Finset (Fin n)) (δ : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1) (hδ : 0 ≤ δ)
    (hψ : ∀ a ∈ s, ∑ i, Complex.normSq (ψ a i 0) = 1)
    (hφ : ∀ a ∈ s, ∑ i, Complex.normSq (φ a i 0) = 1)
    (hd : ∀ a ∈ s, (∑ i, Complex.normSq (ψ a i 0 - φ a i 0)) ≤ 2 * δ) :
    |(∑ i ∈ event,
        ((∑ a ∈ s, (w a : ℂ) • (ψ a * (ψ a).conjTranspose)) i i).re) -
      ∑ i ∈ event,
        ((∑ a ∈ s, (w a : ℂ) • (φ a * (φ a).conjTranspose)) i i).re| ≤
          2 * Real.sqrt δ := by
  apply diagonal_mixture_error s w _ _ event _ hw hs
  intro a ha
  simp_rw [pure_diagonal]
  exact born_event_sub_le_twice_sqrt event (ψ a) (φ a) δ hδ (hψ a ha) (hφ a ha)
    (hd a ha)

/-- The existing parsed probability meaning is additive in its density matrix. -/
theorem eventProb_add (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ σ : DensityMat dim) (pr : SProp') :
    eventProb de fuel c dim (ρ + σ) pr =
      eventProb de fuel c dim ρ pr + eventProb de fuel c dim σ pr := by
  classical
  unfold eventProb eventProbAtWidth
  simp only [bandReadsProb, Matrix.mul_add, Matrix.trace_add]
  have hi (p : Prop) [Decidable p] (a b : ℂ) :
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    split_ifs <;> simp
  simp_rw [hi]
  exact List.sum_map_add

/-- The existing parsed probability meaning is linear over complex scalar multiples. -/
theorem eventProb_smul (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (z : ℂ) (ρ : DensityMat dim) (pr : SProp') :
    eventProb de fuel c dim (z • ρ) pr = z * eventProb de fuel c dim ρ pr := by
  classical
  unfold eventProb eventProbAtWidth
  simp only [bandReadsProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hi (p : Prop) [Decidable p] (a : ℂ) :
      (if p then z * a else 0) = z * (if p then a else 0) := by
    split_ifs <;> simp
  simp_rw [hi]
  exact List.sum_map_mul_left _ _ _

private theorem eventProb_weighted_sum {ι : Type*} (de : DefEnv) (fuel : Nat)
    (c : Ctx) (dim : Nat) (s : Finset ι) (w : ι → ℝ)
    (ρ : ι → DensityMat dim) (pr : SProp') :
    eventProb de fuel c dim (∑ a ∈ s, (w a : ℂ) • ρ a) pr =
      ∑ a ∈ s, (w a : ℂ) * eventProb de fuel c dim (ρ a) pr := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := eventProb_smul de fuel c dim 0 (0 : DensityMat dim) pr
    simpa using h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eventProb_add, eventProb_smul, ih]

/-- The parsed `Pr[predicate]` meaning obeys convex error transport for a shared predicate. -/
theorem eventProb_mixture_error {ι : Type*} (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (s : Finset ι) (w : ι → ℝ) (ρ σ : ι → DensityMat dim)
    (pr : SProp') (ε : ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (he : ∀ a ∈ s, |(eventProb de fuel c dim (ρ a) pr).re -
      (eventProb de fuel c dim (σ a) pr).re| ≤ ε) :
    |(eventProb de fuel c dim (∑ a ∈ s, (w a : ℂ) • ρ a) pr).re -
      (eventProb de fuel c dim (∑ a ∈ s, (w a : ℂ) • σ a) pr).re| ≤ ε := by
  rw [eventProb_weighted_sum, eventProb_weighted_sum]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact weighted_error s w _ _ ε hw hs he

/-- This is the existing release mixture, written as its finite convex sum of mask branches. -/
theorem normalized_mix_eq_sum (dim : Nat) (records : List Nat) (ρ : DensityMat dim) :
    (1 / 2 : ℂ) ^ records.length • mix dim records ρ =
      ∑ a : Fin (allMasks records).length,
        (((1 / 2 : ℝ) ^ records.length : ℝ) : ℂ) •
          flipBy dim ((allMasks records)[a.val]) ρ := by
  unfold mix branchSum
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn, Finset.smul_sum]
  congr 1
  push_cast
  rfl

private theorem record_weights_sum (records : List Nat) :
    (∑ _a : Fin (allMasks records).length, (1 / 2 : ℝ) ^ records.length) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, allMasks_length,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

/-- The exact normalized release mixture preserves any common bound for a selected event. -/
theorem record_mix_eventProb_error (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (records : List Nat) (ρ σ : DensityMat dim) (pr : SProp') (ε : ℝ)
    (he : ∀ mask ∈ allMasks records,
      |(eventProb de fuel c dim (flipBy dim mask ρ) pr).re -
        (eventProb de fuel c dim (flipBy dim mask σ) pr).re| ≤ ε) :
    |(eventProb de fuel c dim ((1 / 2 : ℂ) ^ records.length • mix dim records ρ) pr).re -
      (eventProb de fuel c dim ((1 / 2 : ℂ) ^ records.length • mix dim records σ) pr).re| ≤
        ε := by
  rw [normalized_mix_eq_sum, normalized_mix_eq_sum]
  apply eventProb_mixture_error de fuel c dim Finset.univ
    (fun _ ↦ (1 / 2 : ℝ) ^ records.length) _ _ pr ε
  · intro a _
    positivity
  · exact record_weights_sum records
  · intro a _
    exact he _ (List.getElem_mem _)

/-- Forgetting all release-record wires collapses the normalized mask mixture to its core
marginal. This reuses the repository's reset-based `forgetRest`, without a new partial trace. -/
theorem forgetRest_normalized_mix (dim : Nat) (records rs : List Nat)
    (hrecords : ∀ w ∈ records, w ∈ rs) (ρ : DensityMat dim) :
    forgetRest dim rs ((1 / 2 : ℂ) ^ records.length • mix dim records ρ) =
      forgetRest dim rs ρ := by
  rw [FormalRV.QParamSpec.BasisForget.forgetRest_smul, mix,
    forgetRest_branchSum dim rs ρ (allMasks records)
      (fun m hm w hw ↦ hrecords w (allMasks_sub records m hm w hw)), allMasks_length]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hn : (1 / 2 : ℂ) ^ records.length * ((2 ^ records.length : Nat) : ℂ) = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hn, one_smul]

private theorem flipBy_pure_isometry (dim : Nat) (mask : List Nat)
    (hmask : ∀ w ∈ mask, w < dim) :
    ∃ U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ,
      U.conjTranspose * U = 1 ∧
      ∀ ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
        flipBy dim mask (ψ * ψ.conjTranspose) =
          (U * ψ) * (U * ψ).conjTranspose := by
  induction mask with
  | nil => exact ⟨1, by simp, fun ψ ↦ by simp [flipBy_nil]⟩
  | cons w mask ih =>
    obtain ⟨U, hU, hp⟩ := ih (fun v hv ↦ hmask v (List.mem_cons_of_mem _ hv))
    let X := uc_eval (BaseUCom.X w : BaseUCom dim)
    have hX : X.conjTranspose * X = 1 :=
      uc_eval_unitary_of_wellTyped _ (.app1 (hmask w (List.mem_cons_self)))
    refine ⟨X * U, ?_, ?_⟩
    · calc
        _ = U.conjTranspose * (X.conjTranspose * X) * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hX, Matrix.mul_one, hU]
    · intro ψ
      rw [flipBy_cons, hp, xConj_pureV]
      simp only [X, Matrix.mul_assoc]

/-- Every existing record-mask branch is a shared isometry, so the same diagonal event
obeys the original vector-distance bound in that branch. -/
theorem flipBy_born_error (dim : Nat) (mask : List Nat)
    (hmask : ∀ w ∈ mask, w < dim) (event : Finset (Fin (2 ^ dim)))
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1) :
    |(∑ i ∈ event, (flipBy dim mask (ψ * ψ.conjTranspose) i i).re) -
      ∑ i ∈ event, (flipBy dim mask (φ * φ.conjTranspose) i i).re| ≤
        Real.sqrt (∑ i, Complex.normSq (ψ i 0 - φ i 0)) := by
  obtain ⟨U, hU, hp⟩ := flipBy_pure_isometry dim mask hmask
  rw [hp ψ, hp φ]
  simp_rw [pure_diagonal]
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using born_event_isometry_sub_sq_le event U hU ψ φ hψ hφ

/-- The actual normalized record mixture satisfies the pure-vector event bound, even while
the records remain present. A single selected event is used in every paired mask branch. -/
theorem record_mix_born_error (dim : Nat) (records : List Nat)
    (hrecords : ∀ w ∈ records, w < dim) (event : Finset (Fin (2 ^ dim)))
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1) :
    |(∑ i ∈ event,
        (((1 / 2 : ℂ) ^ records.length • mix dim records (ψ * ψ.conjTranspose) :
          DensityMat dim) i i).re) -
      ∑ i ∈ event,
        (((1 / 2 : ℂ) ^ records.length • mix dim records (φ * φ.conjTranspose) :
          DensityMat dim) i i).re| ≤
            Real.sqrt (∑ i, Complex.normSq (ψ i 0 - φ i 0)) := by
  rw [normalized_mix_eq_sum, normalized_mix_eq_sum]
  apply diagonal_mixture_error Finset.univ (fun _ ↦ (1 / 2 : ℝ) ^ records.length)
  · intro a _
    positivity
  · exact record_weights_sum records
  · intro a _
    exact flipBy_born_error dim _
      (fun w hw ↦ hrecords w (allMasks_sub records _ (List.getElem_mem _) w hw))
      event ψ φ hψ hφ

/-- A common isometry followed by the existing record mixture retains the conservative
`2*sqrt δ` budget. In a release/readout composition the existing `cEval_mix` covariance lemma
moves a record-blind channel into this form; that circuit pin is a separate obligation. -/
theorem record_mix_isometry_error (dim : Nat) (records : List Nat)
    (hrecords : ∀ w ∈ records, w < dim) (event : Finset (Fin (2 ^ dim)))
    (U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    |(∑ i ∈ event,
        (((1 / 2 : ℂ) ^ records.length • mix dim records
          ((U * ψ) * (U * ψ).conjTranspose) : DensityMat dim) i i).re) -
      ∑ i ∈ event,
        (((1 / 2 : ℂ) ^ records.length • mix dim records
          ((U * φ) * (U * φ).conjTranspose) : DensityMat dim) i i).re| ≤
            2 * Real.sqrt δ := by
  have hp : (∑ i, Complex.normSq ((U * ψ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hψ]
  have hq : (∑ i, Complex.normSq ((U * φ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hφ]
  have he := record_mix_born_error dim records hrecords event (U * ψ) (U * φ) hp hq
  have heq : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) =
      ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  rw [heq] at he
  apply he.trans
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt hδ]

#verify_clean diagonal_mixture_error
#verify_clean pure_mixture_error
#verify_clean eventProb_add
#verify_clean eventProb_smul
#verify_clean eventProb_mixture_error
#verify_clean normalized_mix_eq_sum
#verify_clean record_mix_eventProb_error
#verify_clean forgetRest_normalized_mix
#verify_clean flipBy_born_error
#verify_clean record_mix_born_error
#verify_clean record_mix_isometry_error

end FormalRV.QParamSpec.BasisMixedEventDistance
