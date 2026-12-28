import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareStraddledModExp
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareStraddledExponent
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTRecoverBound
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareIQFTPureBound
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverOutcome

/-!
# Recovery bound for the straddled one-piece modular exponentiation

This module proves `pure_iqft_selected_ge_recoverableS`: the one-piece loaded modular exponentiation
with straddled exponent windows reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−B}` after the per-bit inverse QFT.

The table of multiplication `j` holds `factorSN` (`HoareStraddledExponent`; here `tableValueSN`): a
window may cross from the first exponent register into the second, and the last may run past the
second's end. The windows' factors multiply to `g^a·(g^{f(N)})^{−b}`, `f(N) = (N − 1)/2 − 2^m`
(Ekerå, ePrint 2017/1122, App. A.2), so the reference is the two-coset input `idealCosetKet` with
the short logarithm `d = (p − 1)/2 + (q − 1)/2 − 2^m` (`arithmetic_reference_eq_cosetKetS`). The
actual loop is within `2√δ` of it, `δ = 2·mults·count/2^cm` (`modexp_vector_errorF`), and the
padding guard `4^{B+1}·2·mults·count ≤ 2^cm` makes `2√δ ≤ 2^{−B}`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec (revN)
open FormalRV.QParamSpec.QftInv (revN_lt revN_revN)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail two_sqrt_error_le_pow)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
  FormalRV.Audit.SharedGadgets.HoarePassResidue FormalRV.Audit.SharedGadgets.HoareLoadedModExp
  FormalRV.Audit.SharedGadgets.HoareWindowValue
open FormalRV.Audit.SharedGadgets.HoareArithmeticReference
  FormalRV.Audit.SharedGadgets.HoareCosetIQFT FormalRV.Audit.SharedGadgets.HoareIQFTIsometry
  FormalRV.Audit.SharedGadgets.HoareIdealOutcome FormalRV.Audit.SharedGadgets.SemanticProof
open FormalRV.Audit.SharedGadgets.HoareIQFTPureBound (pure_isometry_event_error)
open FormalRV.Audit.SharedGadgets.HoareStraddledExponent (factorSN factorS_lt factorS_inverse
  straddled_register_product_signed)
open FormalRV.Audit.CainXu2026.HoareStraddledModExp

/-- CainXu2026's table, as its `geTableValue` reads with the straddled `geFactor` -/
def tableValueSN (bits N g gInv wExp wMul gSep pieceLen nA nE m pass k a : Nat) : Nat :=
  ((if pass = 0 then factorSN N g gInv wExp nA nE m (a % 2 ^ wExp)
    else N - factorSN N gInv g wExp nA nE m (a % 2 ^ wExp)) *
    sourceWindowN bits gSep pieceLen wMul k (a / 2 ^ wExp)) % N

/-- one piece, it is the loaded table of the straddled factor -/
theorem tableValueSN_one_piece (bits N g gInv we wm nA nE m : Nat) :
    tableValueSN bits N g gInv we wm bits bits nA nE m =
      tableF bits N we wm (factorSN N g gInv we nA nE m) (factorSN N gInv g we nA nE m) := rfl

/-- the reference residue of a packed exponent word is its EH signed label with the short
logarithm of the offset base -/
theorem logicalResidueS_packed (g gInv p q we mults ℓ m a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hs : 2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2) (hcover : (ℓ + m) + ℓ ≤ mults * we)
    (ha : a < 2 ^ (ℓ + m)) (hb : b < 2 ^ ℓ) :
    logicalResidueF (p * q) we (fun j ↦ factorSN (p * q) g gInv we (ℓ + m) ((ℓ + m) + ℓ) j)
        mults (revN (ℓ + m) a + 2 ^ (ℓ + m) * revN ℓ b) =
      ((ZMod.unitOfCoprime g hg ^
        ((a : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - 2 ^ m : Nat) : ℤ) * b) :
          (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
  have h := straddled_register_product_signed g gInv p q we (ℓ + m) ℓ mults a b hp hq hpq hp2
    hq2 hg hInv (by rw [show ℓ + m - ℓ = m by omega]; exact hs) hcover ha hb
  rw [show ℓ + m - ℓ = m by omega] at h
  have hv := congrArg (fun z : ZMod (p * q) ↦ z.val) h
  simpa only [ZMod.val_natCast, Nat.mod_mod, logicalResidueF] using hv

/-- fixing the two coset registers' physical order only reindexes their seeds -/
theorem ideal_family_ordered_ketF (dim bits cm N we pb wb EW expBits : Nat)
    (fac : Nat → Nat → Nat) (mults : Nat) (bg : Nat → Bool) (hsep : pb + bits ≤ wb) (c : ℂ) :
    (∑ a, c • f_to_vec dim (idealFamilyF bits cm N we pb wb EW expBits fac mults bg a)) =
    ∑ a, c • f_to_vec dim
      (twoCosetBasis bits cm N pb wb EW expBits bg
        (fun e ↦ if decide (mults % 2 = 1) then 0 else logicalResidueF N we fac mults e.val)
        (fun a ↦ if decide (mults % 2 = 1)
          then logicalResidueF N we fac mults a.1.val else 0) a) := by
  have horder : pb ≤ wb := by omega
  by_cases hm : mults % 2 = 0
  · have hnext : (mults + 1) % 2 = 1 := by omega
    simp only [idealFamilyF, activeBase, hm, hnext, Nat.zero_mul, Nat.one_mul,
      Nat.add_zero, Nat.add_sub_of_le horder, show ¬ (0 : Nat) = 1 from by decide,
      decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hm' : mults % 2 = 1 := by omega
    have hnext : (mults + 1) % 2 = 0 := by omega
    simpa only [idealFamilyF, activeBase, hm', hnext, Nat.zero_mul, Nat.one_mul,
      Nat.add_zero, Nat.add_sub_of_le horder, decide_true, ↓reduceIte] using
      two_coset_roles_ket dim bits cm N wb pb EW expBits bg
        (fun e ↦ logicalResidueF N we fac mults e.val) (fun _ ↦ 0) (Or.inr hsep) c

private theorem uniform_coset_sum_order (dim cm na nb : Nat) (C H : ℂ)
    (F : Nat → Nat → Fin (2 ^ cm) → Fin (2 ^ cm) → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ a : Fin (2 ^ na), ∑ b : Fin (2 ^ nb), ∑ i : Fin (2 ^ cm), ∑ j : Fin (2 ^ cm),
      (C * H) • F a.val b.val i j) =
    ∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm), C •
      (∑ a ∈ Finset.range (2 ^ na), ∑ b ∈ Finset.range (2 ^ nb), H • F a b ij.1 ij.2) := by
  calc
    _ = ∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm),
        ∑ a : Fin (2 ^ na), ∑ b : Fin (2 ^ nb), (C * H) • F a.val b.val ij.1 ij.2 := by
      simpa only [Fintype.sum_prod_type] using
        Fintype.sum_equiv (Equiv.prodComm (Fin (2 ^ na) × Fin (2 ^ nb))
          (Fin (2 ^ cm) × Fin (2 ^ cm)))
          (fun abij ↦ (C * H) • F abij.1.1.val abij.1.2.val abij.2.1 abij.2.2)
          (fun ijab ↦ (C * H) • F ijab.2.1.val ijab.2.2.val ijab.1.1 ijab.1.2)
          (fun _ ↦ rfl)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij _
      simp only [Finset.smul_sum, smul_smul]
      rw [Fin.sum_univ_eq_sum_range (fun a ↦
        ∑ b : Fin (2 ^ nb), (C * H) • F a b.val ij.1 ij.2) (2 ^ na)]
      apply Finset.sum_congr rfl
      intro a _
      exact Fin.sum_univ_eq_sum_range (fun b ↦ (C * H) • F a b ij.1 ij.2) (2 ^ nb)

/-- the straddled loop's reference is the two-coset input of the parsed IQFT/readout, with the
short logarithm of the offset base -/
theorem arithmetic_reference_eq_cosetKetS
    (dim bits cm g gInv p q we mults pb wb EW ℓ m : Nat) (bg : Nat → Bool)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hs : 2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2) (hcover : (ℓ + m) + ℓ ≤ mults * we)
    (hsep : pb + bits ≤ wb) (hbefore : wb + bits ≤ EW) :
    (∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)) •
      f_to_vec dim (idealFamilyF bits cm (p * q) we pb wb EW ((ℓ + m) + ℓ)
        (fun j ↦ factorSN (p * q) g gInv we (ℓ + m) ((ℓ + m) + ℓ) j) mults bg a)) =
      idealCosetKet (decide (mults % 2 = 1)) dim bits cm (p * q) pb wb EW g ℓ m
        ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) bg hg := by
  let fac := fun j ↦ factorSN (p * q) g gInv we (ℓ + m) ((ℓ + m) + ℓ) j
  let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)
  let residue := fun a b : Nat ↦
    ((ZMod.unitOfCoprime g hg ^
      ((a : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - 2 ^ m : Nat) : ℤ) * b) :
      (ZMod (p * q))ˣ) : ZMod (p * q)).val
  let basis := fun (a b : Nat) (i j : Fin (2 ^ cm)) ↦
    writeBits (strideWires (EW + (ℓ + m)) 1 ℓ) (revN ℓ b)
      (writeBits (strideWires EW 1 (ℓ + m)) (revN (ℓ + m) a)
        (writeBits (strideWires wb 1 bits)
          ((if decide (mults % 2 = 1) then residue a b else 0) + j.val * (p * q))
          (writeBits (strideWires pb 1 bits)
            ((if decide (mults % 2 = 1) then 0 else residue a b) + i.val * (p * q)) bg)))
  let ordered := fun (e : Fin (2 ^ ((ℓ + m) + ℓ))) (i j : Fin (2 ^ cm)) ↦
    c • f_to_vec dim
      (writeBits (strideWires wb 1 bits)
        ((if decide (mults % 2 = 1) then
          logicalResidueF (p * q) we fac mults e.val else 0) + j.val * (p * q))
        (writeBits (strideWires pb 1 bits)
          ((if decide (mults % 2 = 1) then 0 else
            logicalResidueF (p * q) we fac mults e.val) + i.val * (p * q))
          (writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) e.val bg)))
  rw [ideal_family_ordered_ketF dim bits cm (p * q) we pb wb EW ((ℓ + m) + ℓ) fac mults bg hsep c]
  simp only [Fintype.sum_prod_type, twoCosetBasis]
  change (∑ e, ∑ i, ∑ j, ordered e i j) = _
  calc
    _ = ∑ ab : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ), ∑ i, ∑ j,
        ordered (packedInputEquiv (ℓ + m) ℓ ab) i j :=
      (Fintype.sum_equiv (packedInputEquiv (ℓ + m) ℓ) _ _ (fun _ ↦ rfl)).symm
    _ = ∑ a : Fin (2 ^ (ℓ + m)), ∑ b : Fin (2 ^ ℓ), ∑ i : Fin (2 ^ cm), ∑ j : Fin (2 ^ cm),
        c • f_to_vec dim (basis a.val b.val i j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [ordered, basis]
      rw [packedInputEquiv_val]
      have hres := logicalResidueS_packed g gInv p q we mults ℓ m a.val b.val
        hp hq hpq hp2 hq2 hg hInv hs hcover a.isLt b.isLt
      simp only [fac, hres]
      apply congrArg (fun f : Nat → Bool ↦ c • f_to_vec dim f)
      exact split_exponent_after_cosets bits pb wb EW (ℓ + m) ℓ
        ((if decide (mults % 2 = 1) then 0 else residue a.val b.val) + i.val * (p * q))
        ((if decide (mults % 2 = 1) then residue a.val b.val else 0) + j.val * (p * q))
        (revN (ℓ + m) a.val) (revN ℓ b.val) bg (by omega) hbefore (revN_lt _ _)
    _ = _ := by
      have hdegree : (ℓ + m) + ℓ = 2 * ℓ + m := by omega
      simpa only [c, hdegree, basis, residue, idealCosetKet] using
        uniform_coset_sum_order dim cm (ℓ + m) ℓ (1 / (2 ^ cm : Nat) : ℂ)
          ((Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m))
          (fun a b i j ↦ f_to_vec dim (basis a b i j))

/-- **The per-bit inverse QFT on the straddled loop's vector reads a recoverable outcome with
probability at least `1 − ehTail − 2^{−B}`.** Only numeric, table, factorisation and period
premises appear. -/
theorem pure_iqft_selected_ge_recoverableS
    (dim bits cm N g gInv p q d we wm pb wb EW mults count ts ctrl ℓ m nA nE A r₀ B : Nat)
    (T : Nat → Nat) (hnA : nA = ℓ + m) (hnE : nE = nA + ℓ)
    (hbits : 0 < bits) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : (g * gInv) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hcover : bits ≤ wm * count) (hts : 2 ^ (we + wm) ≤ ts)
    (hpad : count * wm ≤ 2 * bits + 1)
    (hp : pb + (2 * bits + 1) ≤ wb) (hw : wb + (2 * bits + 1) ≤ EW)
    (he : EW + mults * we ≤ ctrl) (hc : ctrl < dim)
    (htable : ∀ j < mults, ∀ pass < 2, ∀ k < count, ∀ a < ts,
      T (((2 * j + pass) * count + k) * ts + a) =
        tableValueSN bits N g gInv we wm bits bits nA nE j pass k a)
    (hℓ : 0 < ℓ) (hexp : nE ≤ mults * we) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ nA + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ nA) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (hbudget : 4 ^ (B + 1) * (2 * mults * count) ≤ 2 ^ cm) :
    let bg := update (fun _ ↦ false) ctrl true
    let actual := ∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
      f_to_vec dim (actualFamilyF bits cm N we wm count ts pb wb EW nE mults T bg a)
    let U := giqftMat dim 1 EW nE nA
    1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤ ∑ v ∈ Finset.range (2 ^ nE),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) nA)
          (bitWord (fun i ↦ Nat.testBit v (nA + i)) ℓ)
      then (bandReadsProb dim ((List.range nE).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0 := by
  subst hnE hnA
  intro bg actual U
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hp2, hq2, hdlog, hs, -⟩ :=
    FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum p q d m N hpp hqq hNpq hodd hD
  subst hNpq hdlog
  let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)
  let fac := fun j ↦ factorSN (p * q) g gInv we (ℓ + m) ((ℓ + m) + ℓ) j
  let facInv := fun j ↦ factorSN (p * q) gInv g we (ℓ + m) ((ℓ + m) + ℓ) j
  let ideal := ∑ a, c • f_to_vec dim
    (idealFamilyF bits cm (p * q) we pb wb EW ((ℓ + m) + ℓ) fac mults bg a)
  let reference := idealCosetKet (decide (mults % 2 = 1)) dim bits cm (p * q) pb wb EW g ℓ m
    ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) bg hg
  let width := (ℓ + m) + ℓ
  let good : Nat → Prop := fun v ↦
    Recoverable ℓ m ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) A r₀ (bitWord (Nat.testBit v) (ℓ + m))
      (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
  let event := (Finset.univ : Finset (Fin (2 ^ dim))).filter
    (fun i ↦ good (bitWord (fun j ↦ nat_to_funbool dim i.val (EW + j)) width))
  have hmax : max bits (count * wm) ≤ 2 * bits + 1 := max_le (by omega) hpad
  have hp' : pb + max bits (count * wm) ≤ wb := by omega
  have hw' : wb + max bits (count * wm) ≤ EW := by omega
  have hfitM : EW + mults * we ≤ dim := by omega
  have hfit : EW + ((ℓ + m) + ℓ) ≤ dim := by omega
  have hpadE : ∀ i, (ℓ + m) + ℓ ≤ i → i < mults * we → bg (EW + i) = false := by
    intro i _ hi
    exact update_neq (fun _ ↦ false) ctrl (EW + i) true (by omega)
  have hpadP : ∀ i, bits ≤ i → i < count * wm → bg (pb + i) = false := by
    intro i _ hi
    exact update_neq (fun _ ↦ false) ctrl (pb + i) true (by omega)
  have hpadW : ∀ i, bits ≤ i → i < count * wm → bg (wb + i) = false := by
    intro i _ hi
    exact update_neq (fun _ ↦ false) ctrl (wb + i) true (by omega)
  obtain ⟨han, hin, hdist⟩ := modexp_vector_errorF dim bits cm (p * q) we wm mults count ts
    pb wb EW ((ℓ + m) + ℓ) fac facInv T bg hbits hN1
    (fun _ _ ↦ factorS_lt _ _ _ _ _ _ _ _ (by omega))
    (fun _ _ ↦ factorS_inverse _ _ _ _ _ _ _ _ hInv) hcap hcover hts hp' hw' hfit hfitM hpadE
    hpadP hpadW (fun j hj pass hpass k hk a ha ↦ htable j hj pass hpass k hk a ha) mults le_rfl
  have hreference : ideal = reference :=
    arithmetic_reference_eq_cosetKetS dim bits cm g gInv p q we mults pb wb EW ℓ m bg
      hpp hqq hpq hp2 hq2 hg hInv hs hexp (by omega) (by omega)
  have hU : U.conjTranspose * U = 1 :=
    giqftMat_isometry dim 1 EW ((ℓ + m) + ℓ) (ℓ + m) Nat.one_pos (by omega) (Nat.mod_one _)
      (by omega) (by omega) (by omega)
  have herror := (pure_isometry_event_error dim event U hU actual ideal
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
  have hrefpost : c_eval (giqftCom dim 1 EW ((ℓ + m) + ℓ) (ℓ + m))
      (reference * reference.conjTranspose) =
      (U * reference) * (U * reference).conjTranspose := by
    rw [c_eval_giqftCom]
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hin' : (∑ i, Complex.normSq (reference i 0)) = 1 := by rw [← hreference]; exact hin
  have htrace : (Matrix.trace (c_eval (giqftCom dim 1 EW ((ℓ + m) + ℓ) (ℓ + m))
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
    dim bits cm (p * q) pb wb EW 1 ((ℓ + m) + ℓ) g ℓ m ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) A r₀
    bg hg hN1 hsum hguard (by omega) (by omega) hfitw hcap Nat.one_pos (by omega)
    (Nat.mod_one _) (by omega) hℓ hℓm hA hr0 hr htrace
  change 1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim 1 EW ((ℓ + m) + ℓ) (ℓ + m))
          (reference * reference.conjTranspose))).re else 0
    at hideal
  rw [hrefpost] at hideal
  have hle := (abs_sub_le_iff.mp hselected).2
  change 1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤ ∑ v ∈ Finset.range (2 ^ width),
    if good v then
      (bandReadsProb dim ((List.range width).map (fun i ↦ EW + i)) v
        ((U * actual) * (U * actual).conjTranspose)).re else 0
  linarith

#verify_clean tableValueSN_one_piece
#verify_clean logicalResidueS_packed
#verify_clean ideal_family_ordered_ketF
#verify_clean arithmetic_reference_eq_cosetKetS
#verify_clean pure_iqft_selected_ge_recoverableS

end FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound
