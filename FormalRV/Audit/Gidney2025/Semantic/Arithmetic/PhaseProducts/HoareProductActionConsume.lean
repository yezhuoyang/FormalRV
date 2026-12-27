import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSourceConsume

/-!
# Source product rows in pointwise label notation

This module restates the consumed source product rows in the caller's pointwise label notation:
`compute_label_action`, `release_label_action`, `compute_on_action`, `release_on_action` and
`release_on_marginal`. The adapters consume the supplied rows; the action lemmas only identify their already
specified labels.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductActionConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (label label_product label_off)
open HoareProductSuperpositionConsume (canonical canonical_label_below canonical_release_label)
open HoareCascadeConsume (superOf_congr_on)
open GidneyEkera2021.SemanticProof (ppUpto ppAct_off)
open LookupPP (ppAct_bands)
open GidneyEkera2021.SemanticProof (relAct_clears_pp_at_every_k relAct_off)

theorem compute_label_action (v : String → Nat) (f : Nat → Bool) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) = false)
    (q : Nat) (hq : q < v "dim") :
    label v true (canonical v "dim" f) q =
      LookupPP.ppAct (v "k") (v "addrBase") (v "ppBase") f q := by
  have ha (j : Nat) (hj : j < v "k") :
      f (v "addrBase" + j) = (canonical v "dim" f).2.testBit j :=
    (testBit_bitWord (fun i ↦ f (v "addrBase" + i)) (v "k") j hj).symm
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [label_product v true _ j hj,
      (ppAct_bands _ _ _ (canonical v "dim" f).2 hk hsep f hpp ha).1 j hj]
    rfl
  · have ho : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
      intro j hj he
      exact hp ⟨j, hj, he⟩
    rw [ppAct_off _ _ _ hk hsep f q hp, label_off v true _ q ho,
      ← label_off v false _ q ho]
    exact canonical_label_below v "dim" false f hsep hpp q hq

theorem release_label_action (v : String → Nat) (f : Nat → Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) =
      ppUpto (canonical v "dim" f).2 j (v "k"))
    (q : Nat) (hq : q < v "dim") :
    label v false (canonical v "dim" f) q =
      LookupPP.relAct (v "k") (v "addrBase") (v "ppBase") f q := by
  have ha (j : Nat) (hj : j < v "k") :
      f (v "addrBase" + j) = (canonical v "dim" f).2.testBit j :=
    (testBit_bitWord (fun i ↦ f (v "addrBase" + i)) (v "k") j hj).symm
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [label_product v false _ j hj,
      relAct_clears_pp_at_every_k _ _ _ (canonical v "dim" f).2 j hsep f hj hpp ha]
    rfl
  · have ho : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
      intro j hj he
      exact hp ⟨j, hj, he⟩
    rw [relAct_off _ _ _ hsep f q hp, label_off v false _ q ho,
      ← label_off v true _ q ho]
    exact canonical_label_below v "dim" true f hsep hpp q hq

theorem compute_on_action (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) = false)
    (C : BaseCom (v "dim"))
    (row : Block g25PowerProductReq gDefsHere (F + 2) c (v "dim") C) :
    c_eval C (superOf (v "dim") S α lab) = superOf (v "dim") S α
      (fun i ↦ LookupPP.ppAct (v "k") (v "addrBase") (v "ppBase") (lab i)) := by
  rw [HoareProductSourceConsume.compute_on_superposition F c v hv hk hsep hfit S α lab hpp C row]
  exact superOf_congr_on _ _ _ _ _
    (fun i hi q hq ↦ compute_label_action v (lab i) hk hsep (hpp i hi) q hq)

theorem release_on_action (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) =
      ppUpto (canonical v "cb" (lab i)).2 j (v "k"))
    (hzero : ∀ i ∈ S, ∀ q, v "cb" ≤ q →
      q < HoareProductReleaseConsume.endRecord v → lab i q = false)
    (C : BaseCom (v "dim"))
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2) c (v "dim") C) :
    forgetRest (v "dim") (HoareProductReleaseConsume.records v)
      (c_eval C (superOf (v "dim") S α lab)) =
        forgetRest (v "dim") (HoareProductReleaseConsume.records v)
          (superOf (v "dim") S α
            (fun i ↦ LookupPP.relAct (v "k") (v "addrBase") (v "ppBase") (lab i))) := by
  rw [HoareProductSourceConsume.release_on_superposition F c v hv hsep hcb hfit
    S α lab hpp hzero C row]
  apply congrArg _
  exact superOf_congr_on _ _ _ _ _
    (fun i hi q hq ↦ release_label_action v (lab i) hsep (hpp i hi) q hq)

#verify_clean compute_label_action
#verify_clean release_label_action
#verify_clean compute_on_action
#verify_clean release_on_action

open HoareProductReleaseFamily (keepBase keepValues)
open HoareProductFamilyConsume (above)

/-- Consume the source row after a prior call has discarded an adjacent record interval. -/
theorem release_on_marginal (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (cut : Nat) (hcut : v "ppBase" + 2 ^ v "k" ≤ cut) (hcb : cut ≤ v "cb")
    (hfit : HoareProductReleaseConsume.endRecord v ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) =
      ppUpto (canonical v "dim" (lab i)).2 j (v "k"))
    (hzero : ∀ i ∈ S, ∀ q, cut ≤ q →
      q < HoareProductReleaseConsume.endRecord v → lab i q = false)
    (ρ : DensityMat (v "dim"))
    (hρ : forgetRest (v "dim") ((above (v "dim") cut).filter
      (fun q ↦ decide (q < v "cb"))) ρ =
      forgetRest (v "dim") ((above (v "dim") cut).filter
        (fun q ↦ decide (q < v "cb"))) (superOf (v "dim") S α lab))
    (C : BaseCom (v "dim"))
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2) c (v "dim") C) :
    forgetRest (v "dim") ((above (v "dim") cut).filter
      (fun q ↦ decide (q < HoareProductReleaseConsume.endRecord v))) (c_eval C ρ) =
      forgetRest (v "dim") ((above (v "dim") cut).filter
        (fun q ↦ decide (q < HoareProductReleaseConsume.endRecord v)))
        (superOf (v "dim") S α
          (fun i ↦ LookupPP.relAct (v "k") (v "addrBase") (v "ppBase") (lab i))) := by
  let keep := cut - (v "ppBase" + 2 ^ v "k")
  have hb : keepBase (keepValues v keep) = cut := Nat.add_sub_of_le hcut
  have hm (computed : Bool) : superOf (v "dim") S α (fun i ↦ label v computed
      (HoareProductReleaseFamily.member (keepValues v keep) (canonical v "dim" (lab i)))) =
      superOf (v "dim") S α (fun i ↦ label v computed (canonical v "dim" (lab i))) := by
    apply superOf_congr_on
    intro i hi q hq
    have hh := HoareProductSuperpositionConsume.canonical_member (keepValues v keep) (lab i)
      (by simpa only [hb] using! hcb) (by simpa only [hb] using! hzero i hi)
    change HoareProductReleaseFamily.member (keepValues v keep) (canonical v "dim" (lab i)) =
      canonical v "dim" (lab i) at hh
    rw [hh]
  have hin := superOf_congr_on (v "dim") S α
    (fun i ↦ label v true (canonical v "dim" (lab i))) lab
    (fun i hi q hq ↦ canonical_label_below v "dim" true (lab i) hsep (hpp i hi) q hq)
  have hc : v "ppBase" + 2 ^ v "k" + keep = cut := hb
  have step := HoareProductSourceConsume.release_on_marginal F c v hv hsep (hcut.trans hcb)
    hfit keep (by unfold keep; omega) S α (fun i ↦ canonical v "dim" (lab i))
    (fun i _ ↦ HoareProductSuperpositionConsume.canonical_mem v "dim" (lab i)) ρ
    (by rw [hm true, hin, hc]; exact hρ) C row
  rw [hm false, hc] at step
  refine step.trans ?_
  apply congrArg _
  exact superOf_congr_on _ _ _ _ _
    (fun i hi q hq ↦ release_label_action v (lab i) hsep (hpp i hi) q hq)

#verify_clean release_on_marginal

end FormalRV.Audit.Gidney2025.HoareProductActionConsume
