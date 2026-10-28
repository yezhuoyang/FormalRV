import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundChain
import FormalRV.Arithmetic.BitReverseVal

/-!
# Loop of retained-marginal stages

This module proves a loop of retained-marginal stages (`loop_chain`). Each trip's command acts, on the pairs
of labels its admission accepts, as its phases times its label map with its own record band forgotten; the
bands forgotten so far ride through (`preB`). Admission is any predicate blind to the forgotten bands, and a
positive state whose marginal is a family of admitted labels is supported by it (`supported_of_family_off`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ReadoutGraphSupport (Supported)

/-! ### Numbers from bits -/

/-- The number whose low `n` bits are `f`. -/
def natOf (n : Nat) (f : Nat → Bool) : Nat := funbool_to_nat n (fun j ↦ f (n - 1 - j))

theorem natOf_testBit (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (natOf n f).testBit i = f i := by
  unfold natOf
  rw [funbool_to_nat_testBit n _ i hi]
  congr 1; omega

theorem natOf_lt (n : Nat) (f : Nat → Bool) : natOf n f < 2 ^ n := funbool_to_nat_lt n _

/-! ### Support from a marginal family -/

/-- A positive state whose marginal (forgetting `K`) is a family of admitted labels is
supported by any admission blind to `K`. -/
theorem supported_of_family_off {dim : Nat} {ι : Type} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ K → f w = f' w) → Adm f → Adm f')
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest dim K sigma = forgetRest dim K (superOf dim S a lab))
    (hlab : ∀ x ∈ S, Adm (lab x)) : Supported Adm sigma := by
  classical
  let ws : List Nat := (List.range dim).filter (fun q ↦ decide (q ∉ K))
  have hmem : ∀ q, q ∈ ws ↔ q < dim ∧ q ∉ K := by
    intro q; simp [ws]
  have hwsd : ∀ q ∈ ws, q < dim := fun q hq ↦ ((hmem q).mp hq).1
  have hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w := by
    intro w hw q hq hqw
    exact ((hmem q).mp hq).2 (hqw ▸ hw)
  have hdiag : ∀ k : Fin (2 ^ dim), sigma k k ≠ 0 → Adm (labelOf dim k) := by
    intro k hk
    by_contra hna
    let pat : Nat → Bool := fun i ↦ labelOf dim k (ws.getD i 0)
    let m := natOf ws.length pat
    have hpat : ∀ p ∈ ws.zipIdx, labelOf dim k p.1 = Nat.testBit m p.2 := by
      intro p hp
      have h := List.mem_zipIdx_iff_getElem?.mp hp
      have hi : p.2 < ws.length := by
        rw [List.getElem?_eq_some_iff] at h
        exact h.1
      rw [natOf_testBit _ _ _ hi]
      simp [pat, List.getD, h]
    have h1 := HoareUnloop3Coherent.band_read_diag dim ws hwsd m sigma hpos k hk hpat
    apply h1
    rw [← bandReadsProb_forgetRest_eq ws K hK hdis m sigma, he,
      bandReadsProb_forgetRest_eq ws K hK hdis m, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    apply HoareUnloop3Coherent.band_read_pairs dim ws hwsd m (S ×ˢ S) _
      (fun p ↦ lab p.1) (fun p ↦ lab p.2)
    intro p hp _ hmatch
    apply hna
    apply hAdm (lab p.1) _ _ (hlab p.1 (Finset.mem_product.mp hp).1)
    intro q hq hqK
    have hqw : q ∈ ws := (hmem q).mpr ⟨hq, hqK⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hqw
    have hpz : (q, i) ∈ ws.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
    rw [hmatch _ hpz, ← hpat _ hpz]
  intro i j hij
  obtain ⟨hi, hj⟩ := ReadoutGraphSupport.diag_nonzero_of_entry sigma hpos i j hij
  exact ⟨hdiag i hi, hdiag j hj⟩

#verify_clean supported_of_family_off

/-! ### The loop -/

/-- The bands forgotten after `u` trips, latest first. -/
def preB (B : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | u + 1 => B u ++ preB B u

/-- The first `u` trips in loop order. -/
noncomputable def foldC {dim : Nat} (C : Nat → BaseCom dim) (u : Nat) : BaseCom dim :=
  (List.range u).foldl (fun acc k ↦ Com.useq acc (C k)) Com.cskip

theorem foldC_succ {dim : Nat} (C : Nat → BaseCom dim) (u : Nat) :
    foldC C (u + 1) = Com.useq (foldC C u) (C u) := by
  unfold foldC
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The labels after `u` trips. -/
def labAt {ι : Type} (π : Nat → (Nat → Bool) → Nat → Bool) (lab : ι → Nat → Bool) :
    Nat → ι → Nat → Bool
  | 0 => lab
  | u + 1 => fun x ↦ π u (labAt π lab u x)

/-- The amplitudes after `u` trips. -/
noncomputable def ampAt {ι : Type} (φ : Nat → (Nat → Bool) → ℂ)
    (π : Nat → (Nat → Bool) → Nat → Bool) (a : ι → ℂ) (lab : ι → Nat → Bool) : Nat → ι → ℂ
  | 0 => a
  | u + 1 => fun x ↦ ampAt φ π a lab u x * φ u (labAt π lab u x)

theorem preB_lt {dim : Nat} (n : Nat) (B : Nat → List Nat)
    (hB : ∀ u, u < n → ∀ w ∈ B u, w < dim) (u : Nat) (hu : u ≤ n) :
    ∀ w ∈ preB B u, w < dim := by
  induction u with
  | zero => simp [preB]
  | succ m ih =>
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hB m (by omega) w h
    · exact ih (by omega) w h

section loop
variable {dim : Nat} {ι : Type} (n : Nat) (C : Nat → BaseCom dim) (B : Nat → List Nat)
  (hB : ∀ u, u < n → ∀ w ∈ B u, w < dim)
  (Adm : Nat → (Nat → Bool) → Prop) (φ : Nat → (Nat → Bool) → ℂ)
  (π : Nat → (Nat → Bool) → Nat → Bool)
  (hAdm : ∀ u, u < n → ∀ f f', (∀ w, w < dim → w ∉ preB B u → f w = f' w) →
    Adm u f → Adm u f')
  (hkeep : ∀ u, u < n → ∀ f, Adm u f → ∀ w ∈ preB B u, π u f w = f w)
  (hpi : ∀ u, u < n → ∀ f f', Adm u f → Adm u f' →
    (∀ w, w < dim → w ∉ preB B u → f w = f' w) →
    ∀ w, w < dim → w ∉ preB B u → π u f w = π u f' w)
  (hφ : ∀ u, u < n → ∀ f f', Adm u f → Adm u f' →
    (∀ w, w < dim → w ∉ preB B u → f w = f' w) → φ u f = φ u f')
  (rows : ∀ u, u < n → ∀ f g, Adm u f → Adm u g →
    forgetRest dim (B u ++ preB B u) (c_eval (C u) (outerOf dim f g)) =
      forgetRest dim (B u ++ preB B u) ((φ u f * star (φ u g)) • outerOf dim (π u f) (π u g)))
  (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
  (hlab : ∀ u, u < n → ∀ x ∈ S, Adm u (labAt π lab u x))
include hB hAdm hkeep hpi hφ rows hlab

/-- The loop's first `u` trips, with their bands forgotten: the family moved by the trips' label
maps and weighted by their phases. -/
theorem loop_chain : ∀ u, u ≤ n →
    forgetRest dim (preB B u) (c_eval (foldC C u) (superOf dim S a lab)) =
      forgetRest dim (preB B u) (superOf dim S (ampAt φ π a lab u) (labAt π lab u)) := by
  intro u
  induction u with
  | zero =>
    intro _
    show forgetRest dim [] (c_eval Com.cskip _) = _
    rfl
  | succ m ih =>
    intro hm
    have IH := ih (by omega)
    set sigma := c_eval (foldC C m) (superOf dim S a lab) with hsig
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (superOf_psd S a lab)
    have hpre := preB_lt n B hB m (by omega)
    have hsup := supported_of_family_off (preB B m) hpre (Adm m) (hAdm m (by omega)) sigma hpos
      S (ampAt φ π a lab m) (labAt π lab m) IH (hlab m (by omega))
    have st := fam_stage1 (preB B m) (B m) hpre (hB m (by omega)) (Adm m) (hAdm m (by omega))
      (C m) (φ m) (π m) (hkeep m (by omega)) (hpi m (by omega)) (hφ m (by omega))
      (rows m (by omega)) sigma hsup S (ampAt φ π a lab m) (labAt π lab m) (hlab m (by omega))
      IH
    rw [foldC_succ]
    exact st

end loop

#verify_clean loop_chain

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
