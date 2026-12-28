import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwRecover
import FormalRV.QParamSpec.Basis.Probability.PureEventComplement

/-!
# The actual runway family's recoverable outcome, through the complement

`rw_pure_selected_ge_recoverableJ` loses `2√δ` to the coset deviation,
`δ = 2·nM·(P·nW + J0 + 1)/2^cm`, which the padding guard then rounds to a power of two: `2^{-3}` per
run at `c_pad = 28`. The states are normalised, so the failure mass moves less than that: the ideal
family fails with probability at most `ehTail`, and the actual family with probability at most
`(√ehTail + √(2δ))²` (`rw_pure_selected_ge_recoverableJ_compl`, by
`PureEventComplement.pure_isometry_event_ge_compl`). At zero tail the loss is `2δ`, linear in the
number of additions: twice `2^{-cm}` per step. No padding guard is needed.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped BigOperators Classical
open Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.Audit.SharedGadgets
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.WordContract
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)

/-- The failure budget of the runway family: the tail and the deviation, added in the root. -/
noncomputable def rwComplBound (tail : ℝ) (K cm : Nat) : ℝ :=
  1 - (Real.sqrt tail + Real.sqrt (2 * ((K : ℝ) / (2 : ℝ) ^ cm))) ^ 2

/-- **The parsed inverse QFT on the actual runway family reads a recoverable outcome with
probability at least `1 − (√ehTail + √(2δ))²`**, `δ = 2·nM·(P·nW + J0 + 1)/2^cm`. Only numeric,
table, factorisation and period premises. -/
theorem rw_pure_selected_ge_recoverableJ_compl
    (dim P G L cm N g gInv p q d wE wM nM nW tSize pb wb xw ctrl ℓ m A r₀ J0 : Nat)
    (T : Nat → Nat)
    (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : g * gInv % N = 1 % N)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N)
    (hcover : vwWidthN P G L ≤ nW * wM)
    (hT : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a)
    (hpw : pb + P * L ≤ wb) (hwx : wb + P * L ≤ xw) (hxc : xw + ((ℓ + m) + ℓ) ≤ ctrl)
    (hcd : ctrl < dim)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m) :
    let actual := ∑ x ∈ ixSet (P * cm) ((ℓ + m) + ℓ),
      ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)) •
        word dim (rtwN pb wb xw ((ℓ + m) + ℓ) ctrl (P * L) (physT T P G L cm N wE wM nW tSize nM x))
    let U := SemanticProof.giqftMat dim 1 xw ((ℓ + m) + ℓ) (ℓ + m)
    rwComplBound (ehTail ℓ m A r₀) (2 * nM * (P * nW + J0 + 1)) cm ≤
      ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ xw + i)) v
        ((U * actual) * (U * actual)ᴴ)).re else 0 := by
  intro actual U
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hp2, hq2, hdlog, hs, -⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      p q d m N hpp hqq hNpq hodd hD
  subst hNpq hL hdlog
  set c : ℂ := (1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ) with hcd'
  set bg : Nat → Bool := update (fun _ ↦ false) ctrl true with hbg
  let ideal := ∑ x ∈ ixSet (P * cm) ((ℓ + m) + ℓ), c • word dim (rtwN pb wb xw ((ℓ + m) + ℓ) ctrl
    (P * (G + cm)) (idealT G cm P (p * q) (rresN (p * q) g gInv wE (ℓ + m) ((ℓ + m) + ℓ)) nM x))
  let reference := rwIdealKet (decide (nM % 2 = 1)) dim P G cm (p * q) pb wb xw g ℓ m
    ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m)
    bg hg
  let width := (ℓ + m) + ℓ
  let good : Nat → Prop := fun v ↦
    Recoverable ℓ m ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) A r₀ (bitWord (Nat.testBit v) (ℓ + m))
      (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
  let event := (Finset.univ : Finset (Fin (2 ^ dim))).filter
    (fun i ↦ good (bitWord (fun j ↦ nat_to_funbool dim i.val (xw + j)) width))
  obtain ⟨hdist, han, hin⟩ := rw_vector_errorJ (J0 := J0) T (nA := ℓ + m) (nE := (ℓ + m) + ℓ)
    (n := (ℓ + m) + ℓ) rfl hP hG hGL hL2 hN1 hcap hwrap hInv hcover hT hpw hwx hxc hcd c
    (normSq_amp (P * cm) ((ℓ + m) + ℓ))
  have hreference : ideal = reference := rw_ideal_eq dim P G cm g gInv p q wE nM pb wb xw ctrl ℓ m
    hpp hqq hpq hp2 hq2 hg hInv hs hexp hpw hwx hxc
  have hfit : xw + ((ℓ + m) + ℓ) ≤ dim := by omega
  have hU : U.conjTranspose * U = 1 :=
    HoareIQFTIsometry.giqftMat_isometry dim 1 xw ((ℓ + m) + ℓ) (ℓ + m) Nat.one_pos (by omega)
      (Nat.mod_one _) (by omega) (by omega) (by omega)
  have herror := pure_isometry_event_ge_compl dim event U hU actual ideal
    (((2 * nM * (P * nW + J0 + 1) : Nat) : ℝ) / (2 : ℝ) ^ cm) (by positivity) han hin hdist
  have hpure : ∀ (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (i : Fin (2 ^ dim)),
      ((ψ * ψ.conjTranspose) i i).re = Complex.normSq (ψ i 0) := by
    intro ψ i
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hreference] at herror
  have hfitw : xw + width ≤ dim := by dsimp only [width]; omega
  have hdiag (ρ : DensityMat dim) :
      (∑ v ∈ Finset.range (2 ^ width), if good v then
        (bandReadsProb dim ((List.range width).map (fun i ↦ xw + i)) v ρ).re else 0) =
        ∑ i ∈ event, (ρ i i).re := by
    have h := congrArg Complex.re
      (FormalRV.QParamSpec.BasisReadoutEvent.selected_band_eq_diagonal_reading dim xw width ρ
        good hfitw)
    simp only [Complex.re_sum, apply_ite, Complex.zero_re, event, Finset.sum_filter] at h ⊢
    exact h
  have hrefpost : FormalRV.Core.BaseCom.c_eval
      (SemanticProof.giqftCom dim 1 xw ((ℓ + m) + ℓ) (ℓ + m))
      (reference * reference.conjTranspose) =
      (U * reference) * (U * reference).conjTranspose := by
    rw [SemanticProof.c_eval_giqftCom]
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hin' : (∑ i, Complex.normSq (reference i 0)) = 1 := by rw [← hreference]; exact hin
  have htrace : (Matrix.trace (FormalRV.Core.BaseCom.c_eval
      (SemanticProof.giqftCom dim 1 xw ((ℓ + m) + ℓ) (ℓ + m))
      (reference * reference.conjTranspose))).re = 1 := by
    rw [hrefpost, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, hpure]
    rw [sum_normSq_isometry U hU]
    exact hin'
  have hideal := rw_ideal_iqft_recoverable_ge (decide (nM % 2 = 1))
    dim P G cm (p * q) pb wb xw 1 ((ℓ + m) + ℓ) g ℓ m ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) A r₀ bg
    hg hN1 hP hsum
    hguard hpw hwx hfitw hcap Nat.one_pos (by omega) (Nat.mod_one _) (by omega) hℓ
    hℓm hA hr0 hr htrace
  change 1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ xw + i)) v
        (FormalRV.Core.BaseCom.c_eval (SemanticProof.giqftCom dim 1 xw ((ℓ + m) + ℓ) (ℓ + m))
          (reference * reference.conjTranspose))).re else 0
    at hideal
  rw [hrefpost] at hideal
  rw [hdiag ((U * reference) * (U * reference).conjTranspose)] at hideal
  simp only [hpure] at hideal
  change rwComplBound (ehTail ℓ m A r₀) (2 * nM * (P * nW + J0 + 1)) cm ≤
    ∑ v ∈ Finset.range (2 ^ width), if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ xw + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0
  rw [hdiag ((U * actual) * (U * actual).conjTranspose)]
  simp only [hpure]
  have hfail : 1 - ∑ i ∈ event, Complex.normSq ((U * reference) i 0) ≤ ehTail ℓ m A r₀ := by
    linarith
  have hroot := Real.sqrt_le_sqrt hfail
  have hd0 := Real.sqrt_nonneg
    (2 * (((2 * nM * (P * nW + J0 + 1) : Nat) : ℝ) / (2 : ℝ) ^ cm))
  have hf0 := Real.sqrt_nonneg (1 - ∑ i ∈ event, Complex.normSq ((U * reference) i 0))
  have hsq := pow_le_pow_left₀ (add_nonneg hf0 hd0) (add_le_add hroot le_rfl) 2
  unfold rwComplBound
  linarith

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_pure_selected_ge_recoverableJ_compl
