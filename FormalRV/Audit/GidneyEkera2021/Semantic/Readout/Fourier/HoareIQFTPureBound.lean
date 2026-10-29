import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticReference
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass

/-!
# The good-pair bound for the pure readout state

This module proves the GE2021 good-pair bound for the pure readout state at the vector level
(`pure_iqft_selected_ge_sixteenth`); nothing here elaborates or lowers a program. The arithmetic vector
is compared with the modular-product reference by `modexp_vector_error`, the parsed IQFT matrix is an
isometry by `giqftMat_isometry`, the reference is the two-coset input by
`arithmetic_reference_eq_cosetKet`, and the ideal one-eighth bound is `ideal_iqft_selected_ge_eighth`;
the event error passes through the isometry by `pure_isometry_event_error`. All numeric premises are
decoded from the parsed top `requires` through the condition decoders.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTPureBound

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open HoareModExpError HoareArithmeticReference HoareCosetIQFT HoareIQFTIsometry
open HoareIdealOutcome SemanticProof

/-- The diagonal of a pure projector is the Born weight of the vector entry. -/
private theorem pure_diagonal_re {n : Nat} (ψ : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    ((ψ * ψ.conjTranspose) i i).re = Complex.normSq (ψ i 0) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- A shared isometry transports the pure diagonal event bound: no record mixture,
no channel, just the two column vectors before the isometry. -/
theorem pure_isometry_event_error (dim : Nat) (event : Finset (Fin (2 ^ dim)))
    (U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    |(∑ i ∈ event, (((U * ψ) * (U * ψ).conjTranspose) i i).re) -
      ∑ i ∈ event, (((U * φ) * (U * φ).conjTranspose) i i).re| ≤ 2 * Real.sqrt δ := by
  have hp : (∑ i, Complex.normSq ((U * ψ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hψ]
  have hq : (∑ i, Complex.normSq ((U * φ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hφ]
  have heq : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) =
      ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  have he := born_event_sub_le_twice_sqrt event (U * ψ) (U * φ) δ hδ hp hq
    (by rw [heq]; exact hd)
  simpa only [pure_diagonal_re] using he

private theorem selected_diagonal_real (dim base w : Nat) (ρ : DensityMat dim)
    (P : Nat → Prop) (hw : base + w ≤ dim) :
    (∑ v ∈ Finset.range (2 ^ w), if P v then
      (bandReadsProb dim ((List.range w).map (fun j ↦ base + j)) v ρ).re else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ dim))).filter
        (fun i ↦ P (bitWord (fun j ↦ nat_to_funbool dim i.val (base + j)) w)),
        (ρ i i).re := by
  have h := congrArg Complex.re (selected_band_eq_diagonal_reading dim base w ρ P hw)
  simpa only [Complex.re_sum, apply_ite, Complex.zero_re, Finset.sum_filter] using h

/-- The parameter-explicit vector-level core: the parsed IQFT matrix applied to the
actual arithmetic vector has nonzero good-pair exponent-band probability at least
one sixteenth. Only numeric, table, factorization, and period premises appear. -/
theorem pure_iqft_selected_ge_sixteenth
    (dim bits cm N g gInv p q d we wm pb wb EW mults count ts ctrl ℓ m : Nat)
    (T : Nat → Nat)
    (hbits : 0 < bits) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hD : d = p + q)
    (hg : g.Coprime N) (hInv : (g * gInv) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hcover : bits ≤ wm * count) (hts : 2 ^ (we + wm) ≤ ts)
    (hpad : count * wm ≤ 2 * bits + 1)
    (hp : pb + (2 * bits + 1) ≤ wb) (hw : wb + (2 * bits + 1) ≤ EW)
    (he : EW + mults * we ≤ ctrl) (hc : ctrl < dim)
    (htable : ∀ j < mults, ∀ pass < 2, ∀ k < count, ∀ a < ts,
      T (((2 * j + pass) * count + k) * ts + a) =
        HoareModularTableValue.tableValueN bits N g gInv we wm bits bits (ℓ + m) mults
          j pass k a)
    (hwe : 0 < we) (hℓ : 0 < ℓ) (hmod : (ℓ + m) % we = 0)
    (hsize : mults * we = (ℓ + m) + ℓ)
    (hm : 2 ≤ m) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hbudget : 1024 * (2 * mults * count) ≤ 2 ^ cm) :
    let bg := update (fun _ ↦ false) ctrl true
    let actual := ∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (mults * we)) •
      f_to_vec dim (actualFamily bits cm N g gInv we wm (ℓ + m) mults count ts pb wb EW
        (mults * we) mults T bg a)
    let U := giqftMat dim we EW mults (ℓ + m)
    (1 / 16 : ℝ) ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if EHGoodPair m ℓ d (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
            bitWord (Nat.testBit v) (ℓ + m) ≠ 0
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0 := by
  letI : NeZero N := ⟨by omega⟩
  subst N
  subst d
  intro bg actual U
  let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (mults * we)
  let ideal := ∑ a, c • f_to_vec dim
    (idealFamily bits cm (p * q) g gInv we (ℓ + m) mults pb wb EW (mults * we) mults bg a)
  let reference := idealCosetKet (decide (mults % 2 = 1)) dim bits cm (p * q) pb wb EW g ℓ m
    (p + q) bg hg
  let width := (ℓ + m) + ℓ
  let good : Nat → Prop := fun v ↦
    EHGoodPair m ℓ (p + q) (bitWord (Nat.testBit v) (ℓ + m))
      (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
        bitWord (Nat.testBit v) (ℓ + m) ≠ 0
  let event := (Finset.univ : Finset (Fin (2 ^ dim))).filter
    (fun i ↦ good (bitWord (fun j ↦ nat_to_funbool dim i.val (EW + j)) width))
  have hmax : max bits (count * wm) ≤ 2 * bits + 1 := max_le (by omega) hpad
  have hp' : pb + max bits (count * wm) ≤ wb := by omega
  have hw' : wb + max bits (count * wm) ≤ EW := by omega
  have hfit : EW + mults * we ≤ dim := by omega
  have hpadP : ∀ i, bits ≤ i → i < count * wm → bg (pb + i) = false := by
    intro i _ hi
    exact update_neq (fun _ ↦ false) ctrl (pb + i) true (by omega)
  have hpadW : ∀ i, bits ≤ i → i < count * wm → bg (wb + i) = false := by
    intro i _ hi
    exact update_neq (fun _ ↦ false) ctrl (wb + i) true (by omega)
  obtain ⟨han, hin, hdist⟩ := modexp_vector_error dim bits cm (p * q) g gInv we wm
    (ℓ + m) mults count ts pb wb EW (mults * we) T bg hbits (by omega) hInv hcap hcover hts
    hp' hw' hfit le_rfl hpadP hpadW htable mults le_rfl
  have hreference : ideal = reference := by
    dsimp only [ideal, c, reference]
    rw [hsize]
    exact arithmetic_reference_eq_cosetKet dim bits cm g gInv p q we mults pb wb EW ℓ m bg
      hpp hqq hpq hg hInv hwe hmod hsize (by omega) (by omega)
  have hU : U.conjTranspose * U = 1 :=
    giqftMat_isometry dim we EW mults (ℓ + m) hwe (by omega) hmod (by omega) (by omega) hfit
  have herror := (pure_isometry_event_error dim event U hU actual ideal
    (((2 * mults * count : Nat) : ℝ) / (2 : ℝ) ^ cm) (by positivity) han hin hdist).trans
      (FormalRV.Shor.EkeraHastad.ArithmeticBudget.two_sqrt_error_le_sixteenth
        (2 * mults * count) cm hbudget)
  rw [hreference] at herror
  have hfitw : EW + width ≤ dim := by dsimp only [width]; omega
  have hdiag (ρ : DensityMat dim) :
      (∑ v ∈ Finset.range (2 ^ width), if good v then
        (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v ρ).re else 0) =
        ∑ i ∈ event, (ρ i i).re := by
    convert selected_diagonal_real dim EW width ρ good hfitw using 1
    · apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    · simp only [event, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
  have hselected :
      |(∑ v ∈ Finset.range (2 ^ width), if good v then
        (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
          ((U * actual) * (U * actual).conjTranspose)).re else 0) -
        ∑ v ∈ Finset.range (2 ^ width), if good v then
          (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
            ((U * reference) * (U * reference).conjTranspose)).re else 0| ≤ 1 / 16 := by
    rw [hdiag ((U * actual) * (U * actual).conjTranspose),
      hdiag ((U * reference) * (U * reference).conjTranspose)]
    exact herror
  have hpositive : 0 < p + q := by have hp0 := hpp.pos; omega
  have hideal := ideal_iqft_selected_ge_eighth (decide (mults % 2 = 1))
    dim bits cm (p * q) pb wb EW we mults g ℓ m (p + q) bg
    hg hN1 hpositive hsum hm hguard (by omega) (by omega) hfitw hcap hwe (by omega)
    hmod hsize hℓ
  change (1 / 8 : ℝ) ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW mults (ℓ + m))
          (reference * reference.conjTranspose))).re else 0
    at hideal
  have hrefpost : c_eval (giqftCom dim we EW mults (ℓ + m))
      (reference * reference.conjTranspose) =
      (U * reference) * (U * reference).conjTranspose := by
    rw [c_eval_giqftCom]
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hrefpost] at hideal
  have hle := (abs_sub_le_iff.mp hselected).2
  change (1 / 16 : ℝ) ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0
  linarith

#verify_clean pure_isometry_event_error
#verify_clean pure_iqft_selected_ge_sixteenth

-- The pure bound must rest on the vector-level arithmetic error and the IQFT
-- isometry, and must not consult any program lowering or channel theorem.

end FormalRV.Audit.GidneyEkera2021.HoareIQFTPureBound
