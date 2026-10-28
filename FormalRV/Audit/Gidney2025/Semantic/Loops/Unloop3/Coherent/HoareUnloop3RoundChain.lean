import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundCanon

/-!
# Round's four calls as retained-marginal stages

This module runs the round's four calls as retained-marginal stages on a weighted pure family. Each stage uses
only its callee's pair action on admitted labels (read from the callee's parsed row elsewhere): HalfA forgets
its record band, the vent multiplies by its record signs, the swap permutes labels, HalfB forgets its record
band and multiplies by its wrap signs. `fam_stage1` is one stage and `round_chain` the four stages.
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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ReadoutGraphSupport (Meets Supported marginal_stage evalLin meets_invariant
  supported_of_satCells)

/-! ### Stage tools -/

/-- A retained-marginal stage on a weighted pure family: each admitted pair gains the label
phases `φ` and moves to `π` (the forward coherent row's `fam_stage`, at weight `1`). -/
theorem fam_stage1 {dim : Nat} {ι : Type} (rs R : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hR : ∀ w ∈ R, w < dim) (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Adm f → Adm f')
    (C : BaseCom dim) (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ rs, π f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) →
      ∀ w, w < dim → w ∉ rs → π f w = π f' w)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) → φ f = φ f')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ rs) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ rs) ((φ f * star (φ g)) • outerOf dim (π f) (π g)))
    (sigma : DensityMat dim) (hsigma : Supported Adm sigma)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hlab : ∀ x ∈ S, Adm (lab x))
    (he : forgetRest dim rs sigma = forgetRest dim rs (superOf dim S a lab)) :
    forgetRest dim (R ++ rs) (c_eval C sigma) = forgetRest dim (R ++ rs)
      (superOf dim S (fun x ↦ a x * φ (lab x)) (fun x ↦ π (lab x))) := by
  have he' : forgetRest dim rs sigma = forgetRest dim rs (∑ p ∈ S ×ˢ S,
      (a p.1 * star (a p.2)) • outerOf dim (lab p.1) (lab p.2)) := by
    rw [he, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
  have stage := marginal_stage rs R hrs hR Adm hAdm (evalLin C)
    (fun f g ↦ φ f * star (φ g)) π hkeep hpi
    (fun f g f' g' hf hg hf' hg' hoff ↦ by
      show φ f * star (φ g) = φ f' * star (φ g')
      rw [hφ f f' hf hf' (fun q hq hr ↦ (hoff q hq hr).1),
        hφ g g' hg hg' (fun q hq hr ↦ (hoff q hq hr).2)]) rows
    sigma hsigma (S ×ˢ S) (fun p ↦ a p.1 * star (a p.2))
    (fun p ↦ lab p.1) (fun p ↦ lab p.2)
    (fun p hp _ ↦ ⟨hlab p.1 (Finset.mem_product.mp hp).1, hlab p.2 (Finset.mem_product.mp hp).2⟩)
    he'
  change forgetRest dim (R ++ rs) (evalLin C sigma) = _
  rw [stage, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
  congr 1
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [star_mul']
  congr 1
  ring

/-- Fixed admission cells of a positive state follow from a family marginal. -/
theorem supported_of_family1 {dim : Nat} {ι : Type} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hLK : ∀ p ∈ L, ∀ w ∈ K, p.1 ≠ w)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest dim K sigma = forgetRest dim K (superOf dim S a lab))
    (hlab : ∀ x ∈ S, Meets L (lab x)) : Supported (Meets L) sigma := by
  apply supported_of_satCells L hL sigma
  apply satCells_of_forgetRest L K hL hK hLK sigma hpos
  rw [he]
  apply satCells_forgetRest L K hLK
  rw [Shor.ProgramAdapters.CircPairRail.superOf_pairs]
  apply satCells_sum
  intro p hp
  exact satCells_smul _ (satCells_outerOf L hL _ _ (hlab p.1 (Finset.mem_product.mp hp).1)
    (hlab p.2 (Finset.mem_product.mp hp).2))

theorem superOf_psd {dim : Nat} {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) :
    (superOf dim S a lab).PosSemidef := by
  rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem outerOf_congr {dim : Nat} (f f' g g' : Nat → Bool) (hf : ∀ q, q < dim → f q = f' q)
    (hg : ∀ q, q < dim → g q = g' q) : outerOf dim f g = outerOf dim f' g' := by
  unfold outerOf
  rw [FormalRV.SQIRPort.f_to_vec_congr dim f f' hf, FormalRV.SQIRPort.f_to_vec_congr dim g g' hg]

/-! ### The round's four stages -/

section chain
variable {dim : Nat} (bandA bandB : List Nat) (hA : ∀ w ∈ bandA, w < dim)
  (hB : ∀ w ∈ bandB, w < dim)
  (cmdA cmdV cmdS cmdB : BaseCom dim)
  (LA LV LB : List (Nat × Bool)) (hLA : ∀ p ∈ LA, p.1 < dim) (hLV : ∀ p ∈ LV, p.1 < dim)
  (hLB : ∀ p ∈ LB, p.1 < dim) (hLVd : ∀ p ∈ LV, ∀ w ∈ bandA, p.1 ≠ w)
  (hLBd : ∀ p ∈ LB, ∀ w ∈ bandA, p.1 ≠ w)
  (ws : List Nat) (bad : Finset Nat) (hws : ∀ q ∈ ws, q < dim)
  (hwsd : ∀ w ∈ bandA, ∀ q ∈ ws, q ≠ w)
  (πA πS πB : (Nat → Bool) → Nat → Bool) (φV φB : (Nat → Bool) → ℂ)
  (rowsA : ∀ f g, Meets LA f → Meets LA g →
    forgetRest dim bandA (c_eval cmdA (outerOf dim f g)) =
      forgetRest dim bandA (outerOf dim (πA f) (πA g)))
  (hpiA : ∀ f f', (∀ w, w < dim → f w = f' w) → ∀ w, w < dim → πA f w = πA f' w)
  (rowsV : ∀ f g, Meets LV f → Meets LV g →
    c_eval cmdV (outerOf dim f g) = (φV f * star (φV g)) • outerOf dim f g)
  (hφV : ∀ f f', (∀ w, w < dim → w ∉ bandA → f w = f' w) → φV f = φV f')
  (rowsS : ∀ f g, c_eval cmdS (outerOf dim f g) = outerOf dim (πS f) (πS g))
  (hkeepS : ∀ f, ∀ w ∈ bandA, πS f w = f w)
  (hpiS : ∀ f f', (∀ w, w < dim → w ∉ bandA → f w = f' w) →
    ∀ w, w < dim → w ∉ bandA → πS f w = πS f' w)
  (rowsB : ∀ f g, Meets LB f → AvoidsBand ws bad f → Meets LB g → AvoidsBand ws bad g →
    forgetRest dim bandB (c_eval cmdB (outerOf dim f g)) =
      forgetRest dim bandB ((φB f * star (φB g)) • outerOf dim (πB f) (πB g)))
  (hkeepB : ∀ f, Meets LB f → ∀ w ∈ bandA, πB f w = f w)
  (hpiB : ∀ f f', (∀ w, w < dim → w ∉ bandA → f w = f' w) →
    ∀ w, w < dim → w ∉ bandA → πB f w = πB f' w)
  (hφB : ∀ f f', (∀ w, w < dim → w ∉ bandA → f w = f' w) → φB f = φB f')
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab0 : ι → Nat → Bool)
  (h0A : ∀ x ∈ S, Meets LA (lab0 x)) (h1V : ∀ x ∈ S, Meets LV (πA (lab0 x)))
  (h3B : ∀ x ∈ S, Meets LB (πS (πA (lab0 x))))
  (h3W : ∀ x ∈ S, AvoidsBand ws bad (πS (πA (lab0 x))))
include hA hB hLA hLV hLB hLVd hLBd hws hwsd rowsA hpiA rowsV hφV rowsS hkeepS hpiS rowsB hkeepB
  hpiB hφB h0A h1V h3B h3W

/-- The round as four retained-marginal stages: the output, with both record bands
forgotten, is the family moved by the four label maps and weighted by the two sign phases. -/
theorem round_chain :
    forgetRest dim (bandB ++ bandA)
      (c_eval (Com.useq cmdA (Com.useq cmdV (Com.useq cmdS cmdB))) (superOf dim S a lab0)) =
    forgetRest dim (bandB ++ bandA)
      (superOf dim S (fun x ↦ a x * φV (πA (lab0 x)) * φB (πS (πA (lab0 x))))
        (fun x ↦ πB (πS (πA (lab0 x))))) := by
  set sigma0 := superOf dim S a lab0
  have hpos0 : sigma0.PosSemidef := superOf_psd S a lab0
  -- HalfA
  have sA : forgetRest dim bandA (c_eval cmdA sigma0) =
      forgetRest dim bandA (superOf dim S a (fun x ↦ πA (lab0 x))) := by
    have st := fam_stage1 [] bandA (by simp) hA (Meets LA)
      (fun f f' h hf ↦ meets_invariant [] LA hLA (by simp) f f' h hf) cmdA (fun _ ↦ 1) πA
      (by simp) (fun f f' _ _ h w hw _ ↦ hpiA f f' (fun q hq ↦ h q hq (by simp)) w hw)
      (fun _ _ _ _ _ ↦ rfl)
      (fun f g hf hg ↦ by
        rw [List.append_nil, star_one, mul_one, one_smul]; exact rowsA f g hf hg)
      sigma0 (supported_of_family1 [] (by simp) LA hLA (by simp) sigma0 hpos0 S a lab0 rfl h0A)
      S a lab0 h0A rfl
    simpa only [List.append_nil, mul_one] using st
  -- the vent
  set sigma1 := c_eval cmdA sigma0
  have hpos1 : sigma1.PosSemidef := c_eval_psd_preserving _ _ hpos0
  have sV : forgetRest dim bandA (c_eval cmdV sigma1) =
      forgetRest dim bandA (superOf dim S (fun x ↦ a x * φV (πA (lab0 x)))
        (fun x ↦ πA (lab0 x))) := by
    have st := fam_stage1 bandA [] hA (by simp) (Meets LV)
      (meets_invariant bandA LV hLV hLVd) cmdV φV (fun f ↦ f) (fun _ _ _ _ ↦ rfl)
      (fun f f' _ _ h w hw hr ↦ h w hw hr) (fun f f' _ _ h ↦ hφV f f' h)
      (fun f g hf hg ↦ by rw [List.nil_append, rowsV f g hf hg])
      sigma1 (supported_of_family1 bandA hA LV hLV hLVd sigma1 hpos1 S a _ sA h1V)
      S a (fun x ↦ πA (lab0 x)) h1V sA
    simpa only [List.nil_append] using st
  -- the swap
  set sigma2 := c_eval cmdV sigma1
  have sS : forgetRest dim bandA (c_eval cmdS sigma2) =
      forgetRest dim bandA (superOf dim S (fun x ↦ a x * φV (πA (lab0 x)))
        (fun x ↦ πS (πA (lab0 x)))) := by
    have st := fam_stage1 bandA [] hA (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) cmdS
      (fun _ ↦ 1) πS (fun f _ w hw ↦ hkeepS f w hw) (fun f f' _ _ h ↦ hpiS f f' h)
      (fun _ _ _ _ _ ↦ rfl)
      (fun f g _ _ ↦ by rw [List.nil_append, star_one, mul_one, one_smul, rowsS f g])
      sigma2 (fun _ _ _ ↦ ⟨trivial, trivial⟩) S _ (fun x ↦ πA (lab0 x)) (fun _ _ ↦ trivial) sV
    simpa only [List.nil_append, mul_one] using st
  -- HalfB
  set sigma3 := c_eval cmdS sigma2
  have hpos3 : sigma3.PosSemidef :=
    c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ hpos1)
  let AdmB : (Nat → Bool) → Prop := fun f ↦ Meets LB f ∧ AvoidsBand ws bad f
  have hAdmB : ∀ f f', (∀ w, w < dim → w ∉ bandA → f w = f' w) → AdmB f → AdmB f' := by
    intro f f' hoff ⟨hm, ha⟩
    refine ⟨meets_invariant bandA LB hLB hLBd f f' hoff hm, ?_⟩
    intro m hm' hpat
    apply ha m hm'
    intro p hp
    have hq := List.fst_mem_of_mem_zipIdx hp
    rw [hoff p.1 (hws _ hq) (fun hw ↦ hwsd _ hw _ hq rfl)]
    exact hpat p hp
  have hsup3 : Supported AdmB sigma3 := by
    have he3 : forgetRest dim bandA sigma3 = forgetRest dim bandA (∑ p ∈ S ×ˢ S,
        ((a p.1 * φV (πA (lab0 p.1))) * star (a p.2 * φV (πA (lab0 p.2)))) •
          outerOf dim (πS (πA (lab0 p.1))) (πS (πA (lab0 p.2)))) := by
      rw [sS, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    exact supported_and _ _ sigma3
      (supported_of_family1 bandA hA LB hLB hLBd sigma3 hpos3 S _ _ sS h3B)
      (supported_avoids_of_marginal bandA ws hA hws hwsd bad sigma3 hpos3 (S ×ˢ S) _
        (fun p ↦ πS (πA (lab0 p.1))) (fun p ↦ πS (πA (lab0 p.2))) he3
        (fun p hp _ ↦ h3W p.1 (Finset.mem_product.mp hp).1))
  have sB := fam_stage1 bandA bandB hA hB AdmB hAdmB cmdB φB πB
    (fun f hf w hw ↦ hkeepB f hf.1 w hw) (fun f f' _ _ h ↦ hpiB f f' h)
    (fun f f' _ _ h ↦ hφB f f' h)
    (fun f g hf hg ↦ by
      rw [forgetRest_append, forgetRest_append, rowsB f g hf.1 hf.2 hg.1 hg.2])
    sigma3 hsup3 S _ (fun x ↦ πS (πA (lab0 x))) (fun x hx ↦ ⟨h3B x hx, h3W x hx⟩) sS
  show forgetRest dim (bandB ++ bandA) (c_eval cmdB sigma3) = _
  rw [sB]

end chain

#verify_clean fam_stage1
#verify_clean supported_of_family1
#verify_clean round_chain

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
