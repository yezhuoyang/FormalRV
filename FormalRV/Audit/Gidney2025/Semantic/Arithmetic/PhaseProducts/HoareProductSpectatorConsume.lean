import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSourceConsume
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Basis.BasisSpectator

/-!
# Product-release row with arbitrary future spectators

This module consumes the local product-release row while retaining arbitrary future spectators. Polarization
obtains the cross terms from the universal amplitude row (`familyLinear`, `pair_of_families`), and
structural locality then attaches independent ket and bra spectators without tracing them away
(`frame_pair`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductSpectatorConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (Index indices label)
open HoareProductFamilyConsume (ampCtx)
open HoareProductReleaseConsume (endRecord records release_on_records)
open HoareProductSourceConsume (release_requires)
open Matrix

noncomputable def familyLinear {I : Type} (dim : Nat) (S : Finset I)
    (f : I → Nat → Bool) : (I → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ where
  toFun a := ∑ i ∈ S, a i • f_to_vec dim (f i)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z a := by simp [Finset.smul_sum, smul_smul]

theorem pair_of_families {I : Type} (dim : Nat) (S : Finset I)
    (f g : I → Nat → Bool) (C : BaseCom dim) (rs : List Nat)
    (row : ∀ a, forgetRest dim rs (c_eval C (superOf dim S a f)) =
      forgetRest dim rs (superOf dim S a g)) (i j : I) (hi : i ∈ S) (hj : j ∈ S) :
    forgetRest dim rs (c_eval C (outerOf dim (f i) (f j))) =
      forgetRest dim rs (outerOf dim (g i) (g j)) := by
  have h := marginal_pair_of_pure_family C rs (familyLinear dim S f)
    (familyLinear dim S g) (by
      intro a
      simpa only [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
        familyLinear, LinearMap.coe_mk, AddHom.coe_mk] using! row a)
    (fun x ↦ if x = i then 1 else 0) (fun x ↦ if x = j then 1 else 0)
  simpa [familyLinear, outerOf, hi, hj] using! h

theorem frame_pair (dim : Nat) (ws rs : List Nat) (hn : ws.Nodup)
    (hw : ∀ q ∈ ws, q < dim) (C : BaseCom dim)
    (hl : ∀ q ∈ ws, ComAvoids q C) (hr : ∀ q ∈ ws, ∀ r ∈ rs, r ≠ q)
    (f g f0 g0 u v u0 v0 : Nat → Bool)
    (hz : ∀ q ∈ ws, f0 q = false ∧ g0 q = false ∧ u0 q = false ∧ v0 q = false)
    (hi : ∀ q, q < dim → q ∉ ws → f q = f0 q ∧ g q = g0 q)
    (ho : ∀ q, q < dim → q ∉ ws → u q = u0 q ∧ v q = v0 q)
    (hs : ∀ q ∈ ws, u q = f q ∧ v q = g q)
    (row : forgetRest dim rs (c_eval C (outerOf dim f0 g0)) =
      forgetRest dim rs (outerOf dim u0 v0)) :
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs (outerOf dim u v) := by
  let xs := spectatorFactors ws f
  let ys := adjointFactors (spectatorFactors ws g)
  have hxy : ∀ p ∈ xs ++ ys, p.1 < dim ∧ ComAvoids p.1 C ∧ ∀ r ∈ rs, r ≠ p.1 := by
    intro p hp
    have hpw : p.1 ∈ ws := by
      rcases List.mem_append.mp hp with hp | hp
      · exact spectatorFactors_mem ws f p hp
      · obtain ⟨a, ha, he⟩ := adjointFactors_mem _ p hp
        rw [← he]
        exact spectatorFactors_mem ws g a ha
    exact ⟨hw _ hpw, hl _ hpw, hr _ hpw⟩
  have hf := spectatorFactors_vec dim ws hn hw f f0 (fun q hq ↦ (hz q hq).1)
    (fun q hq hnq ↦ (hi q hq hnq).1)
  have hg := spectatorFactors_vec dim ws hn hw g g0 (fun q hq ↦ (hz q hq).2.1)
    (fun q hq hnq ↦ (hi q hq hnq).2)
  have hu := spectatorFactors_vec dim ws hn hw u u0 (fun q hq ↦ (hz q hq).2.2.1)
    (fun q hq hnq ↦ (ho q hq hnq).1)
  have hv := spectatorFactors_vec dim ws hn hw v v0 (fun q hq ↦ (hz q hq).2.2.2)
    (fun q hq hnq ↦ (ho q hq hnq).2)
  have huf : spectatorFactors ws u = spectatorFactors ws f := by
    apply List.map_congr_left
    intro q hq
    rw [(hs q hq).1]
  have hvg : spectatorFactors ws v = spectatorFactors ws g := by
    apply List.map_congr_left
    intro q hq
    rw [(hs q hq).2]
  rw [huf] at hu
  rw [hvg] at hv
  have he := marginal_pair_frame_products C rs xs ys hxy _ _ row
  have expand (a b : Nat → Bool) :
      ((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * outerOf dim a b *
        (ys.map (fun p ↦ pad_u dim p.1 p.2)).prod) =
      (((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * f_to_vec dim a) *
        (((spectatorFactors ws g).map (fun p ↦ pad_u dim p.1 p.2)).prod *
          f_to_vec dim b)ᴴ) := by
    rw [show ys = adjointFactors (spectatorFactors ws g) from rfl, adjointFactors_prod,
      Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [expand, expand, show xs = spectatorFactors ws f from rfl, hf, hg, hu, hv] at he
  exact he

#verify_clean pair_of_families
#verify_clean frame_pair

end FormalRV.Audit.Gidney2025.HoareProductSpectatorConsume
