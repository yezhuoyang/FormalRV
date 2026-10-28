import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSuperpositionConsume

/-!
# Parsed coherent product rows at the caller's amplitude family

This module consumes each parsed coherent product row at the caller's amplitude family: the `requires` of
the compute and release calls (`compute_requires`, `release_requires`), the compute row on a superposition
(`compute_on_superposition`), and the release row on a marginal and on a superposition (`release_row`,
`release_on_marginal`, `release_on_superposition`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductSourceConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (label)
open HoareProductFamilyConsume (ampCtx)
open HoareProductSuperpositionConsume (canonical)
open HoareProductReleaseFamily (keepBase keepValues keep_lookup)
open GidneyEkera2021.SemanticProof (ppUpto)

theorem compute_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim") :
    SProp'.holds gDefsHere (F + 2) c g25PowerProductReq.requires := by
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  change _ ∧ _ ∧ _
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (va _) hk,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hsep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va _))) (va _) hfit⟩

theorem release_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim") :
    SProp'.holds gDefsHere (F + 2) c HoarePowerProductRelease.releaseReq.requires := by
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  change _ ∧ _ ∧ _
  exact ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hsep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va _))) (va _) hcb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (HoarePowerProductRelease.width_value (F + 2) c _ (hv _))) (va _) hfit⟩

theorem compute_on_superposition (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) = false)
    (C : BaseCom (v "dim"))
    (row : Block g25PowerProductReq gDefsHere (F + 2) c (v "dim") C) :
    c_eval C (superOf (v "dim") S α lab) =
      superOf (v "dim") S α (fun i ↦ label v true (canonical v "dim" (lab i))) := by
  apply HoareProductSuperpositionConsume.compute_on_superposition
    g25PowerProductReq F c v hv hsep hfit HoareLeafContracts.powerProduct_fields.2.1
    HoareLeafContracts.powerProduct_fields.2.2 S α lab hpp C
  intro g
  unfold Block at row
  rw [HoareLeafContracts.powerProduct_fields.1] at row
  exact row g (compute_requires F (ampCtx c g) v hv hk hsep hfit)

theorem release_row (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (keep : Nat) (hk : keep ≤ v "cb" - (v "ppBase" + 2 ^ v "k"))
    (C : BaseCom (v "dim"))
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2) c (v "dim") C) :
    ∀ g, BlockAt HoarePowerProductRelease.releaseReq gDefsHere (F + 2)
      (ampCtx (c.withVar "keep" (keep : ℂ)) g) (v "dim") C := by
  intro g
  unfold Block at row
  rw [HoarePowerProductRelease.release_fields.1] at row
  refine row keep ?_ g ?_
  · rw [valN_toN (HoarePowerProductRelease.keep_bound_value (F + 2) c v hv hcb)]
    omega
  · exact release_requires F (ampCtx (c.withVar "keep" (keep : ℂ)) g)
      (keepValues v keep) (keep_lookup c v hv keep) hsep hcb hfit

theorem release_on_marginal (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (keep : Nat) (hk : keep ≤ v "cb" - (v "ppBase" + 2 ^ v "k"))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → HoareProductFamily.Index)
    (hcan : ∀ i ∈ S, canon i ∈ HoareProductFamily.indices v "dim")
    (ρ : DensityMat (v "dim"))
    (hρ : forgetRest (v "dim")
      ((HoareProductFamilyConsume.above (v "dim") (v "ppBase" + 2 ^ v "k" + keep)).filter
        (fun q ↦ decide (q < v "cb"))) ρ =
      forgetRest (v "dim")
        ((HoareProductFamilyConsume.above (v "dim") (v "ppBase" + 2 ^ v "k" + keep)).filter
          (fun q ↦ decide (q < v "cb"))) (superOf (v "dim") S α
            (fun i ↦ label v true
              (HoareProductReleaseFamily.member (keepValues v keep) (canon i)))))
    (C : BaseCom (v "dim"))
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2) c (v "dim") C) :
    forgetRest (v "dim")
      ((HoareProductFamilyConsume.above (v "dim") (v "ppBase" + 2 ^ v "k" + keep)).filter
        (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v))) (c_eval C ρ) =
      forgetRest (v "dim")
        ((HoareProductFamilyConsume.above (v "dim") (v "ppBase" + 2 ^ v "k" + keep)).filter
          (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)))
          (superOf (v "dim") S α (fun i ↦ label v false
            (HoareProductReleaseFamily.member (keepValues v keep) (canon i)))) := by
  have hm : keepBase (keepValues v keep) ≤ v "cb" := by
    change v "ppBase" + 2 ^ v "k" + keep ≤ v "cb"
    omega
  exact HoareProductFamilyConsume.release_on_marginal HoarePowerProductRelease.releaseReq
    F (c.withVar "keep" (keep : ℂ)) (keepValues v keep) (keep_lookup c v hv keep) hsep
    (Nat.le_add_right _ _) hm hfit HoarePowerProductRelease.release_fields.2.1
    HoarePowerProductRelease.release_fields.2.2 S α canon hcan C ρ hρ
    (release_row F c v hv hsep hcb hfit keep hk C row)

theorem release_on_superposition (F : Nat) (c : Ctx) (v : String → Nat)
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
          (superOf (v "dim") S α (fun i ↦ label v false (canonical v "dim" (lab i)))) := by
  let keep := v "cb" - (v "ppBase" + 2 ^ v "k")
  have hfull : keepBase (keepValues v keep) = v "cb" := Nat.add_sub_of_le hcb
  apply HoareProductSuperpositionConsume.release_on_superposition
    HoarePowerProductRelease.releaseReq F (c.withVar "keep" (keep : ℂ))
    (keepValues v keep) (keep_lookup c v hv keep) hsep hcb hfull hfit
    HoarePowerProductRelease.release_fields.2.1 HoarePowerProductRelease.release_fields.2.2
    S α lab hpp hzero C ?_
  exact release_row F c v hv hsep hcb hfit keep (Nat.le_refl _) C row

#verify_clean compute_requires
#verify_clean release_requires
#verify_clean release_row
#verify_clean release_on_marginal
#verify_clean compute_on_superposition
#verify_clean release_on_superposition

end FormalRV.Audit.Gidney2025.HoareProductSourceConsume
