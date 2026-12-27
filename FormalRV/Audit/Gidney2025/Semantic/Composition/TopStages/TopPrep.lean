import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopQftBr
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeCanon

/-!
# Gradient preparation as the entry into the gradient frame

This module reads the framed `gGradientPrep` row as the entry into the gradient frame. The row,
polarized over its amplitude table, sends a pair of members with a clear gradient band to the pair
dressed by the fixed gradient unitary `gU` (`gp_vec`, `gp_row`, `gp_pair`); read in the frame `frameP`,
the stage moves no label (`prep_stage`).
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
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open ScatterBandFramed (lin lout wire over_lin lin_band spect wire_inj)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_at bandOverW_off)

/-- a command followed by the entry into the gradient frame -/
noncomputable def frameP (dim A M : Nat) (C : BaseCom dim) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun X := (gU dim A M)ᴴ * c_eval C X * gU dim A M
  map_add' X Y := by simp only [c_eval_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by simp only [c_eval_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem frameP_apply (dim A M : Nat) (C : BaseCom dim) (X : DensityMat dim) :
    frameP dim A M C X = (gU dim A M)ᴴ * c_eval C X * gU dim A M := rfl

theorem frameP_psd (dim A M : Nat) (C : BaseCom dim) (X : DensityMat dim)
    (hX : X.PosSemidef) : (frameP dim A M C X).PosSemidef := by
  rw [frameP_apply]
  have h2 := (c_eval_psd_preserving C X hX).mul_mul_conjTranspose_same (gU dim A M)ᴴ
  rwa [conjTranspose_conjTranspose] at h2

/-- the members' column as a linear map of the table -/
noncomputable def gpIn (dim A M : Nat) : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ where
  toFun α := ∑ z ∈ Finset.range (2 ^ dim), α z • f_to_vec dim (lin dim A M z)
  map_add' α β := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t α := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    RingHom.id_apply]

/-- conjugation by the frame, as a linear map -/
noncomputable def conjU (dim A M : Nat) : DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun X := gU dim A M * X * (gU dim A M)ᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem gp_req (F dim A M : Nat) (c : Ctx) (h : GradientPrepFramed.Vals dim A M c)
    (hM : 0 < M) (hfit : ∀ i, i < M → A + 1 + 3 * i < dim) :
    SProp'.holds gDefs F c GradientPrepFramed.row.requires := by
  change SProp'.holds gDefs F c (.and (.cmp .lt (.lit 0) (.var "g"))
    (.allLt "k" (.var "g") (.cmp .lt
      (.add (.add (.var "gradBase") (.mul (.lit 3) (.var "k"))) (.lit 1))
      (.var "dim"))))
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.hM) hM,
    ?_⟩
  intro i hi
  rw [valN_toN (valN_var _ _ _ _ _ h.hM)] at hi
  have hk := h.bind "k" (by decide) (by decide) (by decide) (i : ℂ)
  have hki : (c.withVar "k" (i : ℂ)).lookupVar "k" = (i : ℂ) :=
    lookupVar_withVar_shadows _ _ _
  exact holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ hk.hA) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hki))) (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hk.hd)
    (by have := hfit i hi; omega)

section prep
variable (F dim A M : Nat) (c : Ctx) (h : GradientPrepFramed.Vals dim A M c)
  (hM : 0 < M) (hfit : ∀ i, i < M → A + 1 + 3 * i < dim) (C : BaseCom dim)
  (hblock : Block GradientPrepFramed.row gDefs F c dim C)
include h hM hfit hblock

omit h hM hblock in
/-- the row's `ensures` column is the frame applied to its `assumes` column -/
theorem gp_vec (α : Nat → ℂ) :
    ∑ z ∈ Finset.range (2 ^ dim), ∑ s ∈ Finset.range (2 ^ M),
        (α z * GradientPrepFramed.gph M s / (Real.sqrt ((2 : ℝ) ^ M) : ℂ)) •
          f_to_vec dim (lout dim A M z s) = gU dim A M * gpIn dim A M α := by
  show _ = gU dim A M * ∑ z ∈ Finset.range (2 ^ dim), α z • f_to_vec dim (lin dim A M z)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_smul, gU_vec dim A M hfit _ (fun i hi ↦ lin_band dim A M z i hi),
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [smul_smul, over_lin, mul_div_assoc]

/-- the row at every table: the frame applied to the members' column -/
theorem gp_row (α : Nat → ℂ) :
    c_eval C (gpIn dim A M α * (gpIn dim A M α)ᴴ) =
      conjU dim A M (gpIn dim A M α * (gpIn dim A M α)ᴴ) := by
  let cc : Ctx := { c with amps := ("α", α) :: c.amps }
  have hcc : GradientPrepFramed.Vals dim A M cc := h.amp α
  have hamp : cc.lookupAmp "α" = α := by simp [cc, Ctx.lookupAmp]
  have hb := hblock
  unfold Block at hb
  rw [GradientPrepFramed.row_binders] at hb
  have hBA := hb α (gp_req F dim A M cc hcc hM hfit)
  have hin : Ket.toVec gDefs F cc dim GradientPrepFramed.inKet = gpIn dim A M α := by
    rw [GradientPrepFramed.vec_in F dim A M cc hcc, hamp]; rfl
  have hpre : AssertionHolds gDefs F cc dim GradientPrepFramed.row.assumes
      (gpIn dim A M α * (gpIn dim A M α)ᴴ) := by
    unfold AssertionHolds
    rw [GradientPrepFramed.row_assumes]
    change satisfiesKetStab gDefs F cc dim GradientPrepFramed.inKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (GradientPrepFramed.wires_in F dim A M cc hcc), hin]
  have hpost := hBA _ hpre
  unfold AssertionHolds at hpost
  rw [GradientPrepFramed.row_ensures] at hpost
  change satisfiesKetStab gDefs F cc dim GradientPrepFramed.outKet _ at hpost
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (GradientPrepFramed.wires_out F dim A M cc hcc),
    GradientPrepFramed.vec_out F dim A M cc hcc, hamp, gp_vec dim A M hfit α]
    at hpost
  rw [hpost]
  show _ = gU dim A M * (gpIn dim A M α * (gpIn dim A M α)ᴴ) * (gU dim A M)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- the row's pair rows on two members -/
theorem gp_pair (z z' : Nat) (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim) :
    c_eval C (outerOf dim (lin dim A M z) (lin dim A M z')) =
      gU dim A M * outerOf dim (lin dim A M z) (lin dim A M z') * (gU dim A M)ᴴ := by
  have hp := linear_pair_of_pure_family (ReadoutGraphSupport.evalLin C) (conjU dim A M)
    (gpIn dim A M) (gpIn dim A M) (gp_row F dim A M c h hM hfit C hblock)
    (fun n ↦ if n = z then 1 else 0) (fun n ↦ if n = z' then 1 else 0)
  have hd (y : Nat) (hy : y < 2 ^ dim) :
      gpIn dim A M (fun n ↦ if n = y then 1 else 0) = f_to_vec dim (lin dim A M y) := by
    show ∑ x ∈ Finset.range (2 ^ dim), (if x = y then (1 : ℂ) else 0) •
      f_to_vec dim (lin dim A M x) = _
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_range.mpr hy) (fun x _ hne ↦ by
      rw [ite_eq_right hne, zero_smul]), ite_eq_left rfl, one_smul]
  rw [hd z hz, hd z' hz'] at hp
  exact hp

/-- the entry into the gradient frame moves no admitted label -/
theorem prep_stage {ι : Type} (W B : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hB : ∀ w ∈ B, w < dim) (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w)
    (hBoff : ∀ q ∈ B, ∀ i, i < M → wire A i ≠ q)
    (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B S amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ i, i < M → lab m x (wire A i) = false) :
    BrInv W B S amp lab (frameP dim A M C rho) := by
  obtain ⟨hUU, -⟩ := gU_unitary dim A M hfit
  let Adm : (Nat → Bool) → Prop := fun f ↦ ∀ i, i < M → f (wire A i) = false
  have hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf i hi
    rw [← hag (wire A i) (hfit i hi) (fun hm ↦ hBoff _ hm i hi rfl)]
    exact hf i hi
  have hcanon (f : Nat → Bool) (hf : Adm f) (q : Nat) (hq : q < dim) :
      lin dim A M (bitWord f dim) q = f q := by
    by_cases hb : ∃ i, i < M ∧ q = wire A i
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [lin_band dim A M _ i hi, hf i hi]
    · push Not at hb
      rw [lin, bandOverW_off _ _ _ M q (fun i hi he ↦ hb i hi he), spect,
        writeBits_range, ite_eq_left hq, testBit_bitWord _ _ _ hq]
  have rows : ∀ f g, Adm f → Adm g →
      forgetRest dim ([] ++ B) (frameP dim A M C (outerOf dim f g)) =
        forgetRest dim ([] ++ B) (((1 : ℂ) * star (1 : ℂ)) • outerOf dim f g) := by
    intro f g hf hg
    rw [star_one, mul_one, one_smul]
    have e : outerOf dim f g = outerOf dim (lin dim A M (bitWord f dim))
        (lin dim A M (bitWord g dim)) :=
      HoareUnloop3Coherent.outerOf_congr _ _ _ _ (fun q hq ↦ (hcanon f hf q hq).symm)
        (fun q hq ↦ (hcanon g hg q hq).symm)
    rw [e, frameP_apply, gp_pair F dim A M c h hM hfit C hblock _ _ (bitWord_lt _ _)
      (bitWord_lt _ _)]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have st := stage_plainL W B [] hW hB (fun w hw ↦ absurd hw List.not_mem_nil) hWB
    (fun w hw ↦ absurd hw List.not_mem_nil) S amp lab rho I Adm hAdm hlab
    (frameP dim A M C) (frameP_psd dim A M C) (fun _ ↦ 1) id (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hag w hw hwB ↦ hag w hw hwB) (fun _ _ _ _ _ ↦ rfl) rows
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr st hW (fun m _ x _ ↦ mul_one _) (fun _ _ _ _ _ _ ↦ rfl)

end prep

#verify_clean prep_stage

end FormalRV.Audit.Gidney2025.TopFramed
