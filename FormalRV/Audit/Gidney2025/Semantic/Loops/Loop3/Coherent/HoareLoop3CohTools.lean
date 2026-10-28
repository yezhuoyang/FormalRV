import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3StepRow

/-!
# Generic tools for the coherent gLoop3 row

This module provides generic tools for the coherent `gLoop3` row: a retained-marginal stage on a weighted pure
family (`fam_stage`), support of a state whose marginal is a family admitted by cells that depend on a key
word read from other wires (`keyL`, `keyBranch`, `keyed_supported`), and splitting sums over binary words
(`sum_blocks`, `sum_split`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf cellsInd_eq_one_iff
  cellsInd_eq_zero_of_ne_one entries_of_stab cellsProj_mul_f_to_vec)
open FormalRV.QParamSpec.BasisBandProj (bandProj_mul_f_to_vec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ReadoutGraphSupport (Meets Supported marginal_stage)

/-! ### A stage on a weighted pure family -/

/-- A retained-marginal stage on a weighted pure family: each admitted pair gains the constant
`κ0` and the label phases `φ`, and moves to `π`. -/
theorem fam_stage {dim : Nat} {ι : Type} (rs R : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hR : ∀ w ∈ R, w < dim) (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Adm f → Adm f')
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim) (κ0 : ℂ) (φ : (Nat → Bool) → ℂ)
    (π : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ rs, π f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) →
      ∀ w, w < dim → w ∉ rs → π f w = π f' w)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) → φ f = φ f')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ rs) (Phi (outerOf dim f g)) =
        forgetRest dim (R ++ rs) ((κ0 * (φ f * star (φ g))) • outerOf dim (π f) (π g)))
    (sigma : DensityMat dim) (hsigma : Supported Adm sigma)
    (S : Finset ι) (w : ℂ) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hlab : ∀ x ∈ S, Adm (lab x))
    (he : forgetRest dim rs sigma = forgetRest dim rs (w • superOf dim S a lab)) :
    forgetRest dim (R ++ rs) (Phi sigma) = forgetRest dim (R ++ rs)
      ((w * κ0) • superOf dim S (fun x ↦ a x * φ (lab x)) (fun x ↦ π (lab x))) := by
  have he' : forgetRest dim rs sigma = forgetRest dim rs (∑ p ∈ S ×ˢ S,
      (w * (a p.1 * star (a p.2))) • outerOf dim (lab p.1) (lab p.2)) := by
    rw [he]
    congr 1
    unfold superOf
    rw [Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [smul_smul]
  have stage := marginal_stage rs R hrs hR Adm hAdm Phi
    (fun f g ↦ κ0 * (φ f * star (φ g))) π hkeep hpi
    (fun f g f' g' hf hg hf' hg' hoff ↦ by
      show κ0 * (φ f * star (φ g)) = κ0 * (φ f' * star (φ g'))
      rw [hφ f f' hf hf' (fun q hq hr ↦ (hoff q hq hr).1),
        hφ g g' hg hg' (fun q hq hr ↦ (hoff q hq hr).2)]) rows
    sigma hsigma (S ×ˢ S) (fun p ↦ w * (a p.1 * star (a p.2)))
    (fun p ↦ lab p.1) (fun p ↦ lab p.2)
    (fun p hp _ ↦ ⟨hlab p.1 (Finset.mem_product.mp hp).1, hlab p.2 (Finset.mem_product.mp hp).2⟩)
    he'
  rw [stage]
  congr 1
  unfold superOf
  rw [Finset.smul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [smul_smul, star_mul']
  congr 1
  ring

/-- Fixed admission cells of a positive state follow from a family marginal. -/
theorem supported_of_family {dim : Nat} {ι : Type} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hLK : ∀ p ∈ L, ∀ w ∈ K, p.1 ≠ w)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (S : Finset ι) (w : ℂ) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest dim K sigma = forgetRest dim K (w • superOf dim S a lab))
    (hlab : ∀ x ∈ S, Meets L (lab x)) : Supported (Meets L) sigma := by
  apply ReadoutGraphSupport.supported_of_satCells L hL sigma
  apply satCells_of_forgetRest L K hL hK hLK sigma hpos
  rw [he]
  apply satCells_forgetRest L K hLK
  apply satCells_smul
  unfold superOf
  apply satCells_sum
  intro x hx
  apply satCells_sum
  intro y hy
  exact satCells_smul _ (satCells_outerOf L hL _ _ (hlab x hx) (hlab y hy))

/-! ### Keyed admission -/

/-- The key word a label holds on a list of wires. -/
def keyL (ws : List Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun j ↦ f (ws.getD j 0)) ws.length

/-- Projection onto one key word. -/
noncomputable def keyBranch (dim : Nat) (ws : List Nat) (m : Nat) (rho : DensityMat dim) :
    DensityMat dim :=
  bandProj dim ws (Nat.testBit m) * rho * (bandProj dim ws (Nat.testBit m))ᴴ

theorem key_pattern_iff (ws : List Nat) (f : Nat → Bool) (m : Nat)
    (hm : m < 2 ^ ws.length) :
    (∀ p ∈ ws.zipIdx, f p.1 = Nat.testBit m p.2) ↔ keyL ws f = m := by
  rw [keyL, bitWord_eq_iff _ _ _ hm]
  constructor
  · intro h j hj
    have e := h (ws[j], j) (by
      rw [List.mk_mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hj])
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using e
  · intro h p hp
    have hj : p.2 < ws.length := by
      have hh := List.snd_lt_of_mem_zipIdx hp
      simpa using hh
    have hv := List.fst_eq_of_mem_zipIdx hp
    simp only [Nat.sub_zero] at hv
    have e := h p.2 hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some] at e
    rw [hv]
    exact e

theorem keyBranch_outerOf {dim : Nat} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (hm : m < 2 ^ ws.length) (f g : Nat → Bool) :
    keyBranch dim ws m (outerOf dim f g) =
      (if keyL ws f = m ∧ keyL ws g = m then (1 : ℂ) else 0) • outerOf dim f g := by
  have e : keyBranch dim ws m (outerOf dim f g) =
      (bandProj dim ws (Nat.testBit m) * f_to_vec dim f) *
        (bandProj dim ws (Nat.testBit m) * f_to_vec dim g)ᴴ := by
    simp only [keyBranch, outerOf, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, bandProj_mul_f_to_vec dim ws _ f hws, bandProj_mul_f_to_vec dim ws _ g hws]
  unfold outerOf
  have kf := key_pattern_iff ws f m hm
  have kg := key_pattern_iff ws g m hm
  by_cases h1 : keyL ws f = m
  · rw [if_pos (kf.mpr h1)]
    by_cases h2 : keyL ws g = m
    · rw [if_pos (kg.mpr h2), if_pos ⟨h1, h2⟩, one_smul]
    · rw [if_neg (show ¬ (∀ p ∈ ws.zipIdx, g p.1 = m.testBit p.2) from fun h ↦ h2 (kg.mp h)),
        if_neg (show ¬ (keyL ws f = m ∧ keyL ws g = m) from fun h ↦ h2 h.2), zero_smul]
      simp
  · rw [if_neg (show ¬ (∀ p ∈ ws.zipIdx, f p.1 = m.testBit p.2) from fun h ↦ h1 (kf.mp h)),
      if_neg (show ¬ (keyL ws f = m ∧ keyL ws g = m) from fun h ↦ h1 h.1), zero_smul]
    simp

theorem keyBranch_forgetRest {dim : Nat} (ws rs : List Nat)
    (hdis : ∀ w ∈ rs, ∀ q ∈ ws, q ≠ w) (m : Nat) (rho : DensityMat dim) :
    keyBranch dim ws m (forgetRest dim rs rho) = forgetRest dim rs (keyBranch dim ws m rho) :=
  (forgetRest_conj_comm _ rs (fun w hw ↦ PadComm.bandProj ws (Nat.testBit m) (hdis w hw))
    rho).symm

theorem keyBranch_diag {dim : Nat} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim)
    (rho : DensityMat dim) (i : Fin (2 ^ dim)) :
    keyBranch dim ws (keyL ws (labelOf dim i)) rho i i = rho i i := by
  have hpat : ∀ p ∈ ws.zipIdx,
      nat_to_funbool dim i.val p.1 = Nat.testBit (keyL ws (labelOf dim i)) p.2 :=
    (key_pattern_iff ws (labelOf dim i) _ (bitWord_lt _ _)).mpr rfl
  simp only [keyBranch, FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim _ _ hws,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.star_apply, if_pos hpat, star_one, mul_one, one_mul]

/-- Admission cells chosen by a key word held on other wires: a positive state whose marginal
is a family of admitted labels is supported on admitted labels. -/
theorem keyed_supported {dim : Nat} {ι : Type} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim)
    (K : List Nat) (hK : ∀ w ∈ K, w < dim) (hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w)
    (L : Nat → List (Nat × Bool)) (hL : ∀ m, ∀ p ∈ L m, p.1 < dim)
    (hLK : ∀ m, ∀ p ∈ L m, ∀ w ∈ K, p.1 ≠ w)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (S : Finset ι) (w : ℂ) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest dim K sigma = forgetRest dim K (w • superOf dim S a lab))
    (hlab : ∀ x ∈ S, Meets (L (keyL ws (lab x))) (lab x)) :
    Supported (fun f ↦ Meets (L (keyL ws f)) f) sigma := by
  intro i j hij
  have hdiag := ReadoutGraphSupport.diag_nonzero_of_entry sigma hpos i j hij
  have one (z : Fin (2 ^ dim)) (hz : sigma z z ≠ 0) : Meets (L (keyL ws (labelOf dim z)))
      (labelOf dim z) := by
    set m := keyL ws (labelOf dim z) with hm
    have hmlt : m < 2 ^ ws.length := bitWord_lt _ _
    have hpos' : (keyBranch dim ws m sigma).PosSemidef :=
      hpos.mul_mul_conjTranspose_same _
    have href : satCells dim (L m) (keyBranch dim ws m (w • superOf dim S a lab)) := by
      unfold keyBranch
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      apply satCells_smul
      unfold superOf
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      apply satCells_sum
      intro x hx
      apply satCells_sum
      intro y hy
      apply satCells_smul
      have e := keyBranch_outerOf ws hws m hmlt (lab x) (lab y)
      unfold keyBranch at e
      rw [e]
      by_cases hxy : keyL ws (lab x) = m ∧ keyL ws (lab y) = m
      · rw [if_pos hxy, one_smul]
        have hx' := hlab x hx
        have hy' := hlab y hy
        rw [hxy.1] at hx'
        rw [hxy.2] at hy'
        exact satCells_outerOf (L m) (hL m) _ _ hx' hy'
      · rw [if_neg hxy, zero_smul]
        simp [satCells]
    have hs : satCells dim (L m) (keyBranch dim ws m sigma) := by
      apply satCells_of_forgetRest (L m) K (hL m) hK (hLK m) _ hpos'
      rw [← keyBranch_forgetRest ws K hdis, he, keyBranch_forgetRest ws K hdis]
      exact satCells_forgetRest (L m) K (hLK m) _ href
    apply (cellsInd_eq_one_iff _ _).mp
    by_contra hn
    have hent := entries_of_stab dim _ _ (cellsProj_mul_f_to_vec dim (L m) (hL m)) _ hs z z
    rw [cellsInd_eq_zero_of_ne_one _ _ hn, zero_mul, zero_mul,
      show keyBranch dim ws m sigma z z = sigma z z from keyBranch_diag ws hws sigma z] at hent
    exact hz hent
  exact ⟨one i hdiag.1, one j hdiag.2⟩

/-! ### Words -/

theorem sum_blocks {M : Type*} [AddCommMonoid M] (A : Nat) (F : Nat → M) :
    ∀ n, ∑ x ∈ Finset.range (A * n), F x =
      ∑ y ∈ Finset.range n, ∑ x ∈ Finset.range A, F (x + A * y)
  | 0 => by simp
  | n + 1 => by
    rw [show A * (n + 1) = A * n + A by ring, Finset.sum_range_add, sum_blocks A F n,
      Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Nat.add_comm]

theorem sum_split {M : Type*} [AddCommMonoid M] (a b : Nat) (F : Nat → M) :
    ∑ x ∈ Finset.range (2 ^ (a + b)), F x =
      ∑ y ∈ Finset.range (2 ^ b), ∑ x ∈ Finset.range (2 ^ a), F (x + 2 ^ a * y) := by
  rw [pow_add]
  exact sum_blocks (2 ^ a) F (2 ^ b)

#verify_clean fam_stage
#verify_clean supported_of_family
#verify_clean key_pattern_iff
#verify_clean keyBranch_outerOf
#verify_clean keyBranch_forgetRest
#verify_clean keyBranch_diag
#verify_clean keyed_supported
#verify_clean sum_blocks
#verify_clean sum_split

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
