import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverOutcome

/-!
# The recoverable-outcome bound for the pure readout state

This module proves `pure_iqft_selected_ge_recoverable`: `pure_iqft_selected_ge_sixteenth` with the
recoverable event of Ekerå's lattice step in place of the good pair, at the vector level. The ideal
two-coset reference reads a recoverable outcome with probability at least `1 − ehTail`
(`ideal_iqft_recoverable_ge`); the arithmetic vector is within `2√δ` of it on every event,
`δ = 2·mults·count/2^cm` (`pure_isometry_event_error`); and the padding guard
`4^{B+1}·2·mults·count ≤ 2^cm` makes `2√δ ≤ 2^{-B}` (`Recover.two_sqrt_error_le_pow`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTPureBound

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail two_sqrt_error_le_pow)
open FormalRV.Audit.SharedGadgets.HoareModExpError
  FormalRV.Audit.SharedGadgets.HoareArithmeticReference FormalRV.Audit.SharedGadgets.HoareCosetIQFT
  FormalRV.Audit.SharedGadgets.HoareIQFTIsometry
open FormalRV.Audit.SharedGadgets.HoareIdealOutcome FormalRV.Audit.SharedGadgets.SemanticProof

/-- **The parsed inverse QFT on the actual arithmetic vector reads a recoverable outcome with
probability at least `1 − ehTail − 2^{-B}`.** Only numeric, table, factorization and period
premises appear. -/
theorem pure_iqft_selected_ge_recoverable
    (dim bits cm N g gInv p q d we wm pb wb EW mults count ts ctrl ℓ m A r₀ B : Nat)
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
        SharedGadgets.HoareModularTableValue.tableValueN bits N g gInv we wm bits bits (ℓ + m) mults
          j pass k a)
    (hwe : 0 < we) (hℓ : 0 < ℓ) (hmod : (ℓ + m) % we = 0)
    (hsize : mults * we = (ℓ + m) + ℓ) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (hbudget : 4 ^ (B + 1) * (2 * mults * count) ≤ 2 ^ cm) :
    let bg := update (fun _ ↦ false) ctrl true
    let actual := ∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (mults * we)) •
      f_to_vec dim (actualFamily bits cm N g gInv we wm (ℓ + m) mults count ts pb wb EW
        (mults * we) mults T bg a)
    let U := giqftMat dim we EW mults (ℓ + m)
    1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0 := by
  have : NeZero N := ⟨by omega⟩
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
    Recoverable ℓ m (p + q) A r₀ (bitWord (Nat.testBit v) (ℓ + m))
      (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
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
  have herror := (SharedGadgets.HoareIQFTPureBound.pure_isometry_event_error dim event U hU actual
      ideal
    (((2 * mults * count : Nat) : ℝ) / (2 : ℝ) ^ cm) (by positivity) han hin hdist).trans
      (two_sqrt_error_le_pow (2 * mults * count) cm B hbudget)
  rw [hreference] at herror
  have hfitw : EW + width ≤ dim := by dsimp only [width]; omega
  have hdiag (ρ : DensityMat dim) :
      (∑ v ∈ Finset.range (2 ^ width), if good v then
        (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v ρ).re else 0) =
        ∑ i ∈ event, (ρ i i).re := by
    have h := congrArg Complex.re (selected_band_eq_diagonal_reading dim EW width ρ good hfitw)
    simp only [Complex.re_sum, apply_ite, Complex.zero_re, event, Finset.sum_filter] at h ⊢
    exact h
  have hselected :
      |(∑ v ∈ Finset.range (2 ^ width), if good v then
        (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
          ((U * actual) * (U * actual).conjTranspose)).re else 0) -
        ∑ v ∈ Finset.range (2 ^ width), if good v then
          (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
            ((U * reference) * (U * reference).conjTranspose)).re else 0| ≤ 1 / 2 ^ B := by
    rw [hdiag ((U * actual) * (U * actual).conjTranspose),
      hdiag ((U * reference) * (U * reference).conjTranspose)]
    exact herror
  have hrefpost : c_eval (giqftCom dim we EW mults (ℓ + m))
      (reference * reference.conjTranspose) =
      (U * reference) * (U * reference).conjTranspose := by
    rw [c_eval_giqftCom]
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hin' : (∑ i, Complex.normSq (reference i 0)) = 1 := by rw [← hreference]; exact hin
  have htrace : (Matrix.trace (c_eval (giqftCom dim we EW mults (ℓ + m))
      (reference * reference.conjTranspose))).re = 1 := by
    have hpure : ∀ (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (i : Fin (2 ^ dim)),
        ((ψ * ψ.conjTranspose) i i).re = Complex.normSq (ψ i 0) := by
      intro ψ i
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hrefpost, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, hpure]
    rw [sum_normSq_isometry U hU]
    exact hin'
  have hideal := ideal_iqft_recoverable_ge (decide (mults % 2 = 1))
    dim bits cm (p * q) pb wb EW we mults g ℓ m (p + q) A r₀ bg
    hg hN1 hsum hguard (by omega) (by omega) hfitw hcap hwe (by omega)
    hmod hsize hℓ hℓm hA hr0 hr htrace
  change 1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW mults (ℓ + m))
          (reference * reference.conjTranspose))).re else 0
    at hideal
  rw [hrefpost] at hideal
  have hle := (abs_sub_le_iff.mp hselected).2
  change 1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0
  linarith

#verify_clean pure_iqft_selected_ge_recoverable

end FormalRV.Audit.GidneyEkera2021.HoareIQFTPureBound