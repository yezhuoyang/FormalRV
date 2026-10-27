import FormalRV.Audit.Gidney2025.Semantic.Composition.TopQftStage

/-!
# Readout as a record-writing stage in the gradient frame

This module proves `qft_stage`: the framed `gQftMeasure` given row is a record-writing stage of the branch
invariant in the gradient frame. Each branch of its reading `r` moves an admitted label to the label with
the data word reversed and the records written, weighted by the parsed readout phase `qφ`, once the
adders' records are forgotten. `frameL` reads a command in the gradient frame, and `classical_frame`
shows that a classical state stays classical under a frame change that fixes the record projectors.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open HoareQftMeasureState (Inst Geo)
open QftMeasureFramed (Qr labZ mrow Wr Bn Named)
open ResourceProof (gDefs)

/-- a command read in the gradient frame -/
noncomputable def frameL (dim A M : Nat) (C : BaseCom dim) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun X := (gU dim A M)ᴴ * c_eval C (gU dim A M * X * (gU dim A M)ᴴ) * gU dim A M
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, c_eval_add]
  map_smul' t X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, c_eval_smul, RingHom.id_apply]

theorem frameL_apply (dim A M : Nat) (C : BaseCom dim) (X : DensityMat dim) :
    frameL dim A M C X =
      (gU dim A M)ᴴ * c_eval C (gU dim A M * X * (gU dim A M)ᴴ) * gU dim A M := rfl

theorem frameL_psd (dim A M : Nat) (C : BaseCom dim) (X : DensityMat dim)
    (hX : X.PosSemidef) : (frameL dim A M C X).PosSemidef := by
  rw [frameL_apply]
  have h1 := c_eval_psd_preserving C _ (hX.mul_mul_conjTranspose_same (gU dim A M))
  have h2 := h1.mul_mul_conjTranspose_same (gU dim A M)ᴴ
  rwa [conjTranspose_conjTranspose] at h2

/-- a classical state stays classical under a frame change that fixes the record projectors -/
theorem classical_frame (dim A M : Nat) (ws : List Nat)
    (hws : ∀ q ∈ ws, ∀ i, i < M → A + 1 + 3 * i ≠ q) (Y : DensityMat dim)
    (h : ClassicalOnWires dim ws Y) :
    ClassicalOnWires dim ws ((gU dim A M)ᴴ * Y * gU dim A M) := by
  unfold ClassicalOnWires at h ⊢
  conv_lhs => rw [h]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  exact (gU_keyBranch' dim A M ws hws m.val Y).symm

/-- the frame's action on a pair of dressed labels -/
theorem frame_outer (dim A M : Nat) (a b : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    gU dim A M * (a * bᴴ) * (gU dim A M)ᴴ = (gU dim A M * a) * (gU dim A M * b)ᴴ := by
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- the `ensures` pair of two labels' tables -/
theorem outer_out (Q : Inst) (G : Geo Q) (f g : Nat → Bool) (k : Nat)
    (hk : k < 2 ^ Q.w) :
    outV Q k (αf Q f) * (outV Q k (αf Q g))ᴴ = (qφ Q k f * star (qφ Q k g)) •
      (gU Q.dim Q.gradBase Q.g * outerOf Q.dim (qπ Q k f) (qπ Q k g) * (gU Q.dim Q.gradBase Q.g)ᴴ) := by
  rw [out_f Q G f k hk, out_f Q G g k hk, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, outerOf, frame_outer]

section stage
variable (F : Nat) (v : String → Nat) (c : Ctx) (hc : HoareQftMeasureValues.RowCtx v c)
  (N : QNum v) (C : BaseCom (v "dim"))
  (hrow : SourceRow mrow gDefs (F + 2) c (v "dim") C)
include hc N hrow


/-- the readout as a stage of the branch invariant, in the gradient frame -/
theorem qft_stage {ι : Type} (W B : List Nat)
    (hoff : ∀ q, q ∈ W ∨ q ∈ B → q < v "dim" ∧ ¬ Named (HoareQftMeasureValues.inst v 0) q)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w)
    (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B S amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, QAdm (HoareQftMeasureValues.inst v 0) (lab m x)) :
    BrInv (W ++ Wr (HoareQftMeasureValues.inst v 0) (v "w"))
      (Bn (HoareQftMeasureValues.inst v 0) (v "w" - 1) ++ B) S
      (fun M x ↦ amp (M % 2 ^ W.length) x *
        qφ (HoareQftMeasureValues.inst v 0) (M / 2 ^ W.length) (lab (M % 2 ^ W.length) x))
      (fun M x ↦ qπ (HoareQftMeasureValues.inst v 0) (M / 2 ^ W.length)
        (lab (M % 2 ^ W.length) x))
      (frameL (v "dim") (v "gradBase") (v "g") C rho) := by
  set Q := HoareQftMeasureValues.inst v 0 with hQ
  have G : Geo Q := qgeo v N 0 (Nat.two_pow_pos _)
  have hgb3 := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim; have hg2 := G.g2
  have hw1 := G.w_pos
  set U := gU (v "dim") (v "gradBase") (v "g") with hU
  have hfit : ∀ i, i < v "g" → v "gradBase" + 1 + 3 * i < v "dim" := by
    intro i hi; show Q.gradBase + 1 + 3 * i < Q.dim; have : i < Q.g := hi; omega
  obtain ⟨hUU, -⟩ := gU_unitary (v "dim") (v "gradBase") (v "g") hfit
  have band_of (q : Nat) (hq : ¬ (Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g)) :
      ∀ i, i < v "g" → v "gradBase" + 1 + 3 * i ≠ q := by
    intro i hi; have : i < Q.g := hi; show Q.gradBase + 1 + 3 * i ≠ q; omega
  have hNamed_off (q : Nat) (hq : ¬ Named Q q) :
      ¬ (Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g) := fun h ↦ hq (Or.inl h)
  have hNlt : ∀ w ∈ Wr Q (v "w"), w < v "dim" ∧ Q.cb ≤ w ∧ w < Q.cb + Q.w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr Q _ w).mp hw
    have : j < Q.w := hj
    exact ⟨by show Q.cb + j < Q.dim; omega, by omega, by omega⟩
  have hRm (w : Nat) (hw : w ∈ Bn Q (v "w" - 1)) :
      Q.cb + Q.w ≤ w ∧ w < Q.cb + Q.w + (Q.w - 1) * (Q.g - 1) := by
    have := (QftMeasureFramed.mem_Bn_iff Q G _ w).mp hw
    exact this
  have hW : ∀ w ∈ W, w < v "dim" := fun w hw ↦ (hoff w (Or.inl hw)).1
  have hB : ∀ w ∈ B, w < v "dim" := fun w hw ↦ (hoff w (Or.inr hw)).1
  have hR : ∀ w ∈ Bn Q (v "w" - 1), w < v "dim" := by
    intro w hw; have := hRm w hw; show w < Q.dim; omega
  have hNN : ∀ w ∈ Wr Q (v "w"), w < v "dim" := fun w hw ↦ (hNlt w hw).1
  have recN (q : Nat) (h1 : Q.cb ≤ q) (h2 : q < Q.cb + Q.w + (Q.w - 1) * (Q.g - 1)) :
      Named Q q := Or.inr (Or.inr ⟨h1, by omega⟩)
  have hWR : ∀ w ∈ Bn Q (v "w" - 1), ∀ q ∈ W, q ≠ w := by
    intro w hw q hq he; subst he
    have := hRm q hw
    exact (hoff q (Or.inl hq)).2 (recN q (by omega) (by omega))
  have hNB : ∀ w ∈ B, ∀ q ∈ Wr Q (v "w"), q ≠ w := by
    intro w hw q hq he; subst he
    have := hNlt q hq
    exact (hoff q (Or.inr hw)).2 (recN q (by omega) (by omega))
  have hNR : ∀ w ∈ Bn Q (v "w" - 1), ∀ q ∈ Wr Q (v "w"), q ≠ w := by
    intro w hw q hq he; subst he
    have := hRm q hw; have := hNlt q hq; omega
  -- labels
  have spect (k : Nat) (f : Nat → Bool) (q : Nat) (hq : q < v "dim") (hn : ¬ Named Q q) :
      qπ Q k f q = f q := by
    unfold qπ
    rw [QftMeasureFramed.labZ_spect (Qr Q k) _ _ _ _ _ q hq hn, testBit_bitWord f Q.dim q hq]
  let Adm : (Nat → Bool) → Prop := QAdm Q
  have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hn : Named Q (Q.gradBase + j) := Or.inl ⟨by omega, by omega⟩
      rw [← hag _ (by show Q.gradBase + j < Q.dim; omega)
        (fun hm ↦ (hoff _ (Or.inr hm)).2 hn)]
      exact hf.1 j hj
    · have hn : Named Q (Q.cb + j) := recN _ (by omega) (by omega)
      rw [← hag _ (by show Q.cb + j < Q.dim; omega) (fun hm ↦ (hoff _ (Or.inr hm)).2 hn)]
      exact hf.2 j hj
  have hxw (f f' : Nat → Bool) (hag : ∀ w, w < v "dim" → w ∉ B → f w = f' w) :
      xw Q f = xw Q f' := by
    unfold xw
    apply bitWord_congr
    intro j hj
    have hn : Named Q (Q.base + j) := Or.inr (Or.inl ⟨by omega, by omega⟩)
    exact hag _ (by show Q.base + j < Q.dim; omega) (fun hm ↦ (hoff _ (Or.inr hm)).2 hn)
  -- the frame on a pair of admitted labels is the row's input pair
  have hin (f g : Nat → Bool) (hf : Adm f) (hg : Adm g) :
      U * outerOf (v "dim") f g * Uᴴ = inV Q (αf Q f) * (inV Q (αf Q g))ᴴ := by
    rw [in_f Q G f hf, in_f Q G g hg]
    exact frame_outer _ _ _ _ _
  have hK (K : List Nat) (hK : ∀ q ∈ K, ¬ (Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g)) :
      ∀ q ∈ K, ∀ i, i < v "g" → v "gradBase" + 1 + 3 * i ≠ q :=
    fun q hq ↦ band_of q (hK q hq)
  have hRB3 : ∀ q ∈ Bn Q (v "w" - 1) ++ B, ¬ (Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g) := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · have := hRm q h; omega
    · exact hNamed_off q (hoff q (Or.inr h)).2
  have hN3 : ∀ q ∈ Wr Q (v "w"), ¬ (Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g) := by
    intro q hq; have := hNlt q hq; omega
  have hcl : ∀ f g, Adm f → Adm g →
      ClassicalOnWires (v "dim") (Wr Q (v "w"))
        (frameL (v "dim") (v "gradBase") (v "g") C (outerOf (v "dim") f g)) := by
    intro f g hf hg
    rw [frameL_apply, ← hU, hin f g hf hg]
    exact classical_frame _ _ _ _ (hK _ hN3) _ (q_classical F v c hc N C hrow _ _)
  have rows : ∀ k < 2 ^ (Wr Q (v "w")).length, ∀ f g, Adm f → Adm g →
      forgetRest (v "dim") (Bn Q (v "w" - 1) ++ B)
          (keyBranch (v "dim") (Wr Q (v "w")) k
            (frameL (v "dim") (v "gradBase") (v "g") C (outerOf (v "dim") f g))) =
        forgetRest (v "dim") (Bn Q (v "w" - 1) ++ B)
          ((qφ Q k f * star (qφ Q k g)) • outerOf (v "dim") (qπ Q k f) (qπ Q k g)) := by
    intro k hk f g hf hg
    rw [QftMeasureFramed.Wr_length] at hk
    rw [frameL_apply, ← hU, hin f g hf hg, gU_keyBranch' _ _ _ _ (hK _ hN3),
      gU_forget' _ _ _ _ (hK _ hRB3), forgetRest_append,
      q_branch F v c hc N C hrow k hk, outer_out Q G f g k hk]
    show Uᴴ * forgetRest (v "dim") B (forgetRest (v "dim") (Bn Q (v "w" - 1))
        ((qφ Q k f * star (qφ Q k g)) •
          (U * outerOf (v "dim") (qπ Q k f) (qπ Q k g) * Uᴴ))) * U = _
    rw [← forgetRest_append, GEWordContract.forgetRest_smul',
      gU_forget _ _ _ _ (hK _ hRB3), GEWordContract.forgetRest_smul', Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hkey : ∀ k < 2 ^ (Wr Q (v "w")).length, ∀ f, Adm f → keyL (Wr Q (v "w")) (qπ Q k f) = k := by
    intro k hk f _
    rw [QftMeasureFramed.Wr_length] at hk
    exact QftMeasureFramed.keyL_clab Q G Q.w k (bitWord f Q.dim, 0, 0, 0) le_rfl hk
  exact stage_branchL W B (Bn Q (v "w" - 1)) (Wr Q (v "w")) hW hB hR hNN hWB hWR hNB hNR S amp lab
    rho I Adm hAdm hlab (frameL (v "dim") (v "gradBase") (v "g") C) (frameL_psd _ _ _ C) (qφ Q) (qπ Q)
    (fun k f _ w hw ↦ spect k f w (hB w hw) (hoff w (Or.inr hw)).2)
    (fun k f _ w hw ↦ spect k f w (hW w hw) (hoff w (Or.inl hw)).2)
    hkey
    (fun k f f' _ _ hag w hw hwB ↦ by
      by_cases hn : Named Q w
      · unfold qπ
        rw [QftMeasureFramed.labZ_named (Qr Q k) _ _ _ _ _ _ hn,
          QftMeasureFramed.labZ_named (Qr Q k) _ _ _ _ _ _ hn]
      · rw [spect k f w hw hn, spect k f' w hw hn]; exact hag w hw hwB)
    (fun k f f' _ _ hag ↦ by unfold qφ; rw [hxw f f' hag])
    hcl rows

end stage

#verify_clean qft_stage

end FormalRV.Audit.Gidney2025.TopFramed
