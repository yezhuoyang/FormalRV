import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Examples.Lookup.RealiserGeneric

/-!
# Mixed-state transport for parsed rows

This module gives mixed-state transport for parsed rows: pair sums over admitted labels (`pairSum`,
`Supported`, `supported_pairs`), the retained marginal of a linear map from its pair rows
(`pairMap_conditions`), and one chained stage that forgets one more band (`marginal_stage`).
`satCells_of_marginal` derives the next stage's cell precondition from a positive state's pair-sum marginal.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.ReadoutGraphSupport

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest forgetRest_nil forgetRest_cons resetAt)
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)

/-- The basis index whose label agrees with `f` below `dim`. -/
noncomputable def indexOf (dim : Nat) (f : Nat → Bool) : Fin (2 ^ dim) :=
  ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩

theorem labelOf_indexOf (dim : Nat) (f : Nat → Bool) (q : Nat) (hq : q < dim) :
    labelOf dim (indexOf dim f) q = f q := by
  apply FormalRV.Examples.Lookup.RealiserGeneric.funbool_to_nat_inj_below dim _ _ _ q hq
  unfold labelOf indexOf
  exact funbool_to_nat_nat_to_funbool dim _ (funbool_to_nat_lt dim f)

theorem outerOf_indexOf (dim : Nat) (f g : Nat → Bool) :
    outerOf dim f g =
      outerOf dim (labelOf dim (indexOf dim f)) (labelOf dim (indexOf dim g)) := by
  unfold outerOf
  rw [f_to_vec_congr dim f _ (fun q hq ↦ (labelOf_indexOf dim f q hq).symm),
    f_to_vec_congr dim g _ (fun q hq ↦ (labelOf_indexOf dim g q hq).symm)]

/-- Forgetting a basis pair: zero if the labels disagree on a forgotten wire, otherwise a pair
that agrees on the forgotten wires and is unchanged elsewhere. -/
theorem forgetRest_outerOf_cases (dim : Nat) : ∀ (rs : List Nat) (f g : Nat → Bool),
    (∀ w ∈ rs, w < dim) →
    ((∃ w ∈ rs, f w ≠ g w) ∧ forgetRest dim rs (outerOf dim f g) = 0) ∨
    ((∀ w ∈ rs, f w = g w) ∧ ∃ f' g' : Nat → Bool,
      forgetRest dim rs (outerOf dim f g) = outerOf dim f' g' ∧
      (∀ w, w ∉ rs → f' w = f w ∧ g' w = g w) ∧ (∀ w ∈ rs, f' w = false ∧ g' w = false))
  | [], f, g, _ => Or.inr ⟨by simp, f, g, forgetRest_nil _ _, fun _ _ ↦ ⟨rfl, rfl⟩,
      by simp⟩
  | w :: t, f, g, hlt => by
    have hw : w < dim := hlt w List.mem_cons_self
    have key : ∀ a : Nat → Bool, (if a w then update a w (!a w) else a) = update a w false := by
      intro a
      cases ha : a w
      · simp only [Bool.false_eq_true, ite_false]
        rw [← ha]
        exact (update_self a w).symm
      · rfl
    have hreset : c_eval (resetAt dim w) (outerOf dim f g) =
        (if f w = g w then (1 : ℂ) else 0) •
          outerOf dim (update f w false) (update g w false) := by
      show c_eval (writeCell dim w w) (outerOf dim f g) = _
      rw [writeCell_pair_channel dim w w hw hw, key f, key g]
    rw [forgetRest_cons, hreset]
    by_cases hfg : f w = g w
    · rw [ite_eq_left hfg, one_smul]
      rcases forgetRest_outerOf_cases dim t (update f w false) (update g w false)
          (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq)) with
        ⟨⟨q, hq, hne⟩, hz⟩ | ⟨hagree, f', g', he, hoff, hon⟩
      · left
        refine ⟨⟨q, List.mem_cons_of_mem _ hq, ?_⟩, hz⟩
        by_cases hqw : q = w
        · subst hqw
          simp at hne
        · rwa [update_neq _ _ _ _ hqw, update_neq _ _ _ _ hqw] at hne
      · right
        refine ⟨?_, f', g', he, ?_, ?_⟩
        · intro q hq
          by_cases hqw : q = w
          · subst hqw; exact hfg
          · have := hagree q ((List.mem_cons.mp hq).resolve_left hqw)
            rwa [update_neq _ _ _ _ hqw, update_neq _ _ _ _ hqw] at this
        · intro q hq
          have hqw : q ≠ w := fun h ↦ hq (h ▸ List.mem_cons_self)
          have hqt : q ∉ t := fun h ↦ hq (List.mem_cons_of_mem _ h)
          rw [(hoff q hqt).1, (hoff q hqt).2, update_neq _ _ _ _ hqw, update_neq _ _ _ _ hqw]
          exact ⟨rfl, rfl⟩
        · intro q hq
          by_cases hqt : q ∈ t
          · exact hon q hqt
          · have hqw : q = w := (List.mem_cons.mp hq).resolve_right hqt
            subst hqw
            rw [(hoff q hqt).1, (hoff q hqt).2]
            simp
    · rw [ite_eq_right hfg, zero_smul]
      left
      refine ⟨⟨w, List.mem_cons_self, hfg⟩, ?_⟩
      simpa using! FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul dim t 0 (0 : DensityMat dim)

/-- Summing a pair map against a matrix's entries is linear in the matrix. -/
noncomputable def pairSum (dim : Nat) (K : Fin (2 ^ dim) → Fin (2 ^ dim) → DensityMat dim) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun tau := ∑ i, ∑ j, tau i j • K i j
  map_add' a b := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Matrix.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

theorem pairSum_labelOf (dim : Nat) (K : Fin (2 ^ dim) → Fin (2 ^ dim) → DensityMat dim)
    (a b : Fin (2 ^ dim)) :
    pairSum dim K (outerOf dim (labelOf dim a) (labelOf dim b)) = K a b := by
  change ∑ i, ∑ j, outerOf dim (labelOf dim a) (labelOf dim b) i j • K i j = _
  simp only [outerOf_labelOf_apply, ite_smul, one_smul, zero_smul, ite_and]
  simp

/-- A label meets every cell of a list. -/
def Meets (L : List (Nat × Bool)) (f : Nat → Bool) : Prop := ∀ p ∈ L, f p.1 = p.2

/-- Every nonzero entry of a matrix has both basis labels admitted. -/
def Supported {dim : Nat} (Adm : (Nat → Bool) → Prop) (rho : DensityMat dim) : Prop :=
  ∀ i j : Fin (2 ^ dim), rho i j ≠ 0 → Adm (labelOf dim i) ∧ Adm (labelOf dim j)

theorem supported_of_satCells {dim : Nat} (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (rho : DensityMat dim) (h : satCells dim L rho) : Supported (Meets L) rho :=
  fun i j hne ↦ meets_of_satCells_entry L hL rho h i j hne

/-- A finite pair sum is supported by any admission that holds for its nonzero terms. -/
theorem supported_pairs {dim : Nat} {ι : Type} (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → f w = f' w) → Adm f → Adm f')
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Adm (F x) ∧ Adm (G x)) :
    Supported Adm (∑ x ∈ T, w x • outerOf dim (F x) (G x)) := by
  intro i j hne
  have hentry : (∑ x ∈ T, w x • outerOf dim (F x) (G x)) i j = ∑ x ∈ T,
      (if i = indexOf dim (F x) ∧ j = indexOf dim (G x) then w x else 0) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Matrix.smul_apply, outerOf_indexOf, outerOf_labelOf_apply]
    split_ifs <;> simp
  rw [hentry] at hne
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : i = indexOf dim (F x) ∧ j = indexOf dim (G x)
  · rw [ite_eq_left hc] at hxne
    obtain ⟨hfa, hga⟩ := hmeet x hx hxne
    rw [hc.1, hc.2]
    exact ⟨hAdm (F x) _ (fun q hq ↦ (labelOf_indexOf dim (F x) q hq).symm) hfa,
      hAdm (G x) _ (fun q hq ↦ (labelOf_indexOf dim (G x) q hq).symm) hga⟩
  · rw [ite_eq_right hc] at hxne
    exact absurd rfl hxne

section transport

variable {dim : Nat} (rs : List Nat) (Adm : (Nat → Bool) → Prop)
  (G : (Nat → Bool) → (Nat → Bool) → DensityMat dim)

/-- The pair map read at basis indices. -/
noncomputable def pairKernel (i j : Fin (2 ^ dim)) : DensityMat dim :=
  G (labelOf dim i) (labelOf dim j)

variable (hrs : ∀ w ∈ rs, w < dim)
  (hAdm : ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Adm f → Adm f')
  (hG0 : ∀ f g, Adm f → Adm g → (∃ w ∈ rs, f w ≠ g w) → G f g = 0)
  (hG1 : ∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
    (∀ w, w < dim → w ∉ rs → f w = f' w ∧ g w = g' w) →
    (∀ w ∈ rs, f w = g w) → (∀ w ∈ rs, f' w = g' w) → G f g = G f' g')
include hrs hAdm hG0 hG1

theorem pairSum_outerOf (f g : Nat → Bool) (hf : Adm f) (hg : Adm g) :
    pairSum dim (pairKernel G) (outerOf dim f g) = G f g := by
  rw [outerOf_indexOf, pairSum_labelOf]
  unfold pairKernel
  have hf' := hAdm f _ (fun q hq _ ↦ (labelOf_indexOf dim f q hq).symm) hf
  have hg' := hAdm g _ (fun q hq _ ↦ (labelOf_indexOf dim g q hq).symm) hg
  by_cases hagree : ∀ w ∈ rs, f w = g w
  · apply hG1 _ _ _ _ hf' hg' hf hg
    · intro w hw _
      exact ⟨labelOf_indexOf dim f w hw, labelOf_indexOf dim g w hw⟩
    · intro w hw
      rw [labelOf_indexOf dim f w (hrs w hw), labelOf_indexOf dim g w (hrs w hw)]
      exact hagree w hw
    · exact hagree
  · push_neg at hagree
    obtain ⟨w, hw, hne⟩ := hagree
    rw [hG0 f g hf hg ⟨w, hw, hne⟩]
    apply hG0 _ _ hf' hg'
    refine ⟨w, hw, ?_⟩
    rwa [labelOf_indexOf dim f w (hrs w hw), labelOf_indexOf dim g w (hrs w hw)]

theorem pairSum_forgetRest_outerOf (f g : Nat → Bool) (hf : Adm f) (hg : Adm g) :
    pairSum dim (pairKernel G) (forgetRest dim rs (outerOf dim f g)) = G f g := by
  rcases forgetRest_outerOf_cases dim rs f g hrs with
    ⟨hne, hz⟩ | ⟨hagree, f', g', he, hoff, hon⟩
  · rw [hz, map_zero, hG0 f g hf hg hne]
  · have hf' := hAdm f f' (fun w _ hw ↦ (hoff w hw).1.symm) hf
    have hg' := hAdm g g' (fun w _ hw ↦ (hoff w hw).2.symm) hg
    rw [he, pairSum_outerOf rs Adm G hrs hAdm hG0 hG1 f' g' hf' hg']
    exact hG1 f' g' f g hf' hg' hf hg (fun w _ hw ↦ hoff w hw)
      (fun w hw ↦ (hon w hw).1.trans (hon w hw).2.symm) hagree

/-- A pair map that ignores the forgotten wires factors through forgetting them, on every
state whose nonzero entries are admitted. -/
theorem pairSum_forgetRest (rho : DensityMat dim) (hrho : Supported Adm rho) :
    pairSum dim (pairKernel G) (forgetRest dim rs rho) =
      pairSum dim (pairKernel G) rho := by
  have hexp := expand_outerOf dim rho
  calc pairSum dim (pairKernel G) (forgetRest dim rs rho)
      = pairSum dim (pairKernel G) (forgetRest dim rs
          (∑ i, ∑ j, rho i j • outerOf dim (labelOf dim i) (labelOf dim j))) := by
        rw [← hexp]
    _ = ∑ i, ∑ j, rho i j • G (labelOf dim i) (labelOf dim j) := by
        unfold forgetRest
        simp only [c_eval_finset_sum, c_eval_smul, map_sum, map_smul]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
        by_cases hz : rho i j = 0
        · rw [hz, zero_smul, zero_smul]
        · have hm := hrho i j hz
          rw [← FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest,
            pairSum_forgetRest_outerOf rs Adm G hrs hAdm hG0 hG1 _ _ hm.1 hm.2]
    _ = pairSum dim (pairKernel G) rho := rfl

/-- Pair rows of a linear map on the support of an actual state transport its retained
marginal. Callee rows use `c_eval`; a parent's record projection is also such a map. -/
theorem marginal_of_pair_map (R : List Nat) (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim rs (forgetRest dim R (Phi (outerOf dim f g))) = G f g)
    (sigma tau : DensityMat dim) (hsigma : Supported Adm sigma) (htau : Supported Adm tau)
    (he : forgetRest dim rs sigma = forgetRest dim rs tau) :
    forgetRest dim rs (forgetRest dim R (Phi sigma)) =
      pairSum dim (pairKernel G) tau := by
  have hexp := expand_outerOf dim sigma
  calc forgetRest dim rs (forgetRest dim R (Phi sigma))
      = forgetRest dim rs (forgetRest dim R (Phi
          (∑ i, ∑ j, sigma i j • outerOf dim (labelOf dim i) (labelOf dim j)))) := by
        rw [← hexp]
    _ = ∑ i, ∑ j, sigma i j • G (labelOf dim i) (labelOf dim j) := by
        unfold forgetRest
        simp only [map_sum, map_smul, c_eval_finset_sum, c_eval_smul]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
        by_cases hz : sigma i j = 0
        · rw [hz, zero_smul, zero_smul]
        · have hm := hsigma i j hz
          congr 1
          exact rows _ _ hm.1 hm.2
    _ = pairSum dim (pairKernel G) sigma := rfl
    _ = pairSum dim (pairKernel G) tau := by
        rw [← pairSum_forgetRest rs Adm G hrs hAdm hG0 hG1 sigma hsigma, he,
          pairSum_forgetRest rs Adm G hrs hAdm hG0 hG1 tau htau]

end transport

/-- A command's channel as a linear map. -/
noncomputable def evalLin {dim : Nat} (C : BaseCom dim) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun := c_eval C
  map_add' := c_eval_add C
  map_smul' k x := c_eval_smul C k x

/-- A finite pair sum whose nonzero terms meet the cells satisfies them. -/
theorem satCells_pairs {dim : Nat} {ι : Type} (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Meets L (F x) ∧ Meets L (G x)) :
    satCells dim L (∑ x ∈ T, w x • outerOf dim (F x) (G x)) := by
  apply satCells_sum
  intro x hx
  by_cases hz : w x = 0
  · simp only [hz, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
  · exact satCells_smul _ (satCells_outerOf L hL _ _ (hmeet x hx hz).1 (hmeet x hx hz).2)

/-- The retained pair output `κ • |π f⟩⟨π g|`, forgotten on any `K ⊇ rs`, satisfies both side
conditions on admitted labels when `π` keeps `rs` and neither `π` nor `κ` reads `rs`. -/
theorem pairMap_conditions {dim : Nat} (rs K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (hsub : ∀ w ∈ rs, w ∈ K) (Adm : (Nat → Bool) → Prop)
    (kappa : (Nat → Bool) → (Nat → Bool) → ℂ) (pi : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ rs, pi f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) →
      ∀ w, w < dim → w ∉ rs → pi f w = pi f' w)
    (hkappa : ∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
      (∀ w, w < dim → w ∉ rs → f w = f' w ∧ g w = g' w) → kappa f g = kappa f' g') :
    (∀ f g, Adm f → Adm g → (∃ w ∈ rs, f w ≠ g w) →
      forgetRest dim K (kappa f g • outerOf dim (pi f) (pi g)) = 0) ∧
    (∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
      (∀ w, w < dim → w ∉ rs → f w = f' w ∧ g w = g' w) →
      (∀ w ∈ rs, f w = g w) → (∀ w ∈ rs, f' w = g' w) →
      forgetRest dim K (kappa f g • outerOf dim (pi f) (pi g)) =
        forgetRest dim K (kappa f' g' • outerOf dim (pi f') (pi g'))) := by
  constructor
  · intro f g hf hg ⟨w, hw, hne⟩
    rw [FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul]
    rcases forgetRest_outerOf_cases dim K (pi f) (pi g) hK with ⟨_, hz⟩ | ⟨hagree, _⟩
    · rw [hz, smul_zero]
    · exact absurd ((hkeep f hf w hw).symm.trans ((hagree w (hsub w hw)).trans
        (hkeep g hg w hw))) hne
  · intro f g f' g' hf hg hf' hg' hoff hon hon'
    rw [FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul,
      FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul,
      hkappa f g f' g' hf hg hf' hg' hoff]
    congr 1
    have same (w : Nat) (hw : w ∈ K) : (pi f w = pi g w ↔ pi f' w = pi g' w) := by
      by_cases hr : w ∈ rs
      · rw [hkeep f hf w hr, hkeep g hg w hr, hkeep f' hf' w hr, hkeep g' hg' w hr]
        exact ⟨fun _ ↦ hon' w hr, fun _ ↦ hon w hr⟩
      · rw [hpi f f' hf hf' (fun q hq hqr ↦ (hoff q hq hqr).1) w (hK w hw) hr,
          hpi g g' hg hg' (fun q hq hqr ↦ (hoff q hq hqr).2) w (hK w hw) hr]
    rcases forgetRest_outerOf_cases dim K (pi f) (pi g) hK with
      ⟨⟨w, hw, hne⟩, hz⟩ | ⟨hagree, a, b, he, hab, hab0⟩
    · rcases forgetRest_outerOf_cases dim K (pi f') (pi g') hK with
        ⟨_, hz'⟩ | ⟨hagree', _⟩
      · rw [hz, hz']
      · exact absurd ((same w hw).mpr (hagree' w hw)) hne
    rcases forgetRest_outerOf_cases dim K (pi f') (pi g') hK with
      ⟨⟨w, hw, hne⟩, _⟩ | ⟨_, a', b', he', hab', hab0'⟩
    · exact absurd ((same w hw).mp (hagree w hw)) hne
    rw [he, he']
    have below (x y x' y' : Nat → Bool) (hy0 : Adm y) (hy0' : Adm y')
        (hx : ∀ w, w ∉ K → x w = pi y w) (hx' : ∀ w, w ∉ K → x' w = pi y' w)
        (hx0 : ∀ w ∈ K, x w = false) (hx0' : ∀ w ∈ K, x' w = false)
        (hy : ∀ w, w < dim → w ∉ rs → y w = y' w) :
        f_to_vec dim x = f_to_vec dim x' := by
      apply f_to_vec_congr
      intro w hw
      by_cases hr : w ∈ K
      · rw [hx0 w hr, hx0' w hr]
      · rw [hx w hr, hx' w hr]
        exact hpi y y' hy0 hy0' hy w hw (fun h ↦ hr (hsub w h))
    unfold outerOf
    rw [below a f a' f' hf hf' (fun w hw ↦ (hab w hw).1) (fun w hw ↦ (hab' w hw).1)
        (fun w hw ↦ (hab0 w hw).1) (fun w hw ↦ (hab0' w hw).1)
        (fun w hw hr ↦ (hoff w hw hr).1),
      below b g b' g' hg hg' (fun w hw ↦ (hab w hw).2) (fun w hw ↦ (hab' w hw).2)
        (fun w hw ↦ (hab0 w hw).2) (fun w hw ↦ (hab0' w hw).2)
        (fun w hw hr ↦ (hoff w hw hr).2)]

/-- One chained stage: a retained pair-sum marginal passes through a linear map whose pair rows
on admitted labels are `κ • |π f⟩⟨π g|`, forgetting one more band `R`. -/
theorem marginal_stage {dim : Nat} {ι : Type} (rs R : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hR : ∀ w ∈ R, w < dim) (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Adm f → Adm f')
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (kappa : (Nat → Bool) → (Nat → Bool) → ℂ) (pi : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ rs, pi f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) →
      ∀ w, w < dim → w ∉ rs → pi f w = pi f' w)
    (hkappa : ∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
      (∀ w, w < dim → w ∉ rs → f w = f' w ∧ g w = g' w) → kappa f g = kappa f' g')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ rs) (Phi (outerOf dim f g)) =
        forgetRest dim (R ++ rs) (kappa f g • outerOf dim (pi f) (pi g)))
    (sigma : DensityMat dim) (hsigma : Supported Adm sigma)
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Adm (F x) ∧ Adm (G x))
    (he : forgetRest dim rs sigma =
      forgetRest dim rs (∑ x ∈ T, w x • outerOf dim (F x) (G x))) :
    forgetRest dim (R ++ rs) (Phi sigma) = forgetRest dim (R ++ rs)
      (∑ x ∈ T, (w x * kappa (F x) (G x)) • outerOf dim (pi (F x)) (pi (G x))) := by
  have hK : ∀ q ∈ R ++ rs, q < dim := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hR q hq
    · exact hrs q hq
  obtain ⟨hG0, hG1⟩ := pairMap_conditions rs (R ++ rs) hK
    (fun q hq ↦ List.mem_append_right _ hq) Adm kappa pi hkeep hpi hkappa
  let Gm : (Nat → Bool) → (Nat → Bool) → DensityMat dim :=
    fun f g ↦ forgetRest dim (R ++ rs) (kappa f g • outerOf dim (pi f) (pi g))
  have htau := supported_pairs (dim := dim) Adm
    (fun f f' h ↦ hAdm f f' (fun q hq _ ↦ h q hq)) T w F G hmeet
  have ht := marginal_of_pair_map rs Adm Gm hrs hAdm hG0 hG1 R Phi
    (fun f g hf hg ↦ by
      rw [← FormalRV.QParamSpec.Hoare.forgetRest_append]
      exact rows f g hf hg) sigma _ hsigma htau he
  rw [FormalRV.QParamSpec.Hoare.forgetRest_append, ht, map_sum]
  change _ = c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetChain dim (R ++ rs)) _
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_smul]
  by_cases hz : w x = 0
  · simp only [hz, zero_smul, zero_mul, map_zero]
  rw [map_smul, pairSum_outerOf rs Adm Gm hrs hAdm hG0 hG1 _ _ (hmeet x hx hz).1
    (hmeet x hx hz).2]
  show w x • forgetRest dim (R ++ rs) (kappa (F x) (G x) • outerOf dim (pi (F x)) (pi (G x))) =
    (w x * kappa (F x) (G x)) • forgetRest dim (R ++ rs) (outerOf dim (pi (F x)) (pi (G x)))
  rw [FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul, smul_smul]

/-- The next stage's cell precondition follows from a positive state's pair-sum marginal. -/
theorem satCells_of_marginal {dim : Nat} {ι : Type} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hdis : ∀ p ∈ L, ∀ w ∈ K, p.1 ≠ w)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (he : forgetRest dim K sigma =
      forgetRest dim K (∑ x ∈ T, w x • outerOf dim (F x) (G x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Meets L (F x) ∧ Meets L (G x)) :
    satCells dim L sigma := by
  apply satCells_of_forgetRest L K hL hK hdis sigma hpos
  rw [he]
  exact satCells_forgetRest L K hdis _ (satCells_pairs L hL T w F G hmeet)

/-- Cell admission is invariant under changes off the cells. -/
theorem meets_invariant {dim : Nat} (rs : List Nat) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (hLrs : ∀ p ∈ L, ∀ w ∈ rs, p.1 ≠ w) :
    ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Meets L f → Meets L f' :=
  fun f f' h hf p hp ↦ (h p.1 (hL p hp) (fun hw ↦ hLrs p hp p.1 hw rfl)).symm.trans (hf p hp)

#verify_clean labelOf_indexOf
#verify_clean outerOf_indexOf
#verify_clean forgetRest_outerOf_cases
#verify_clean pairSum_labelOf
#verify_clean supported_of_satCells
#verify_clean supported_pairs
#verify_clean pairSum_outerOf
#verify_clean pairSum_forgetRest_outerOf
#verify_clean pairSum_forgetRest
#verify_clean marginal_of_pair_map
#verify_clean satCells_pairs
#verify_clean pairMap_conditions
#verify_clean marginal_stage
#verify_clean satCells_of_marginal
#verify_clean meets_invariant

end FormalRV.Audit.Gidney2025.ReadoutGraphSupport
