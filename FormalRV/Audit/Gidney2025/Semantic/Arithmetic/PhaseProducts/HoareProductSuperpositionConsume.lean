import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductReleaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Caller families embedded in the product rows' source families

This module embeds arbitrary finite caller families in the source families of the product rows (`canonical`,
`canonical_mem`, `canonical_label_below`, `canonical_release_label`, `canonical_member`) and proves
`compute_on_superposition` and `release_on_superposition`. The conclusions use the supplied local rows; no
product or release channel implementation is used.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductSuperpositionConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open HoareProductFamilyConsume (ampCtx)
open HoareCascadeConsume (superOf_congr_on)
open GidneyEkera2021.SemanticProof (ppUpto)

def canonical (v : String → Nat) (scope : String) (f : Nat → Bool) : Index :=
  (bitWord f (v scope), bitWord (fun j ↦ f (v "addrBase" + j)) (v "k"))

theorem canonical_mem (v : String → Nat) (scope : String) (f : Nat → Bool) :
    canonical v scope f ∈ indices v scope := by
  rw [mem_indices]
  exact ⟨bitWord_lt _ _, bitWord_lt _ _⟩

theorem canonical_label_below (v : String → Nat) (scope : String) (computed : Bool)
    (f : Nat → Bool) (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) =
      if computed then ppUpto (canonical v scope f).2 j (v "k") else false)
    (q : Nat) (hq : q < v scope) : label v computed (canonical v scope f) q = f q := by
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    exact (label_product v computed _ j hj).trans (hpp j hj).symm
  have hpo : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
    intro j hj he
    exact hp ⟨j, hj, he⟩
  by_cases ha : ∃ j < v "k", q = v "addrBase" + j
  · obtain ⟨j, hj, rfl⟩ := ha
    rw [label_address v computed _ hsep j hj]
    exact testBit_bitWord _ _ _ hj
  rw [label_off v computed _ q hpo, writeBits_stride_off _ _ _ _ _ _ (by
    intro j hj he
    exact ha ⟨j, hj, by simpa only [Nat.one_mul] using! he⟩)]
  exact testBit_bitWord _ _ _ hq

theorem canonical_release_label (v : String → Nat) (f : Nat → Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) =
      ppUpto (canonical v "cb" f).2 j (v "k"))
    (hzero : ∀ q, v "cb" ≤ q → q < v "dim" → f q = false)
    (q : Nat) (hq : q < v "dim") : label v true (canonical v "cb" f) q = f q := by
  by_cases hb : q < v "cb"
  · exact canonical_label_below v "cb" true f hsep hpp q hb
  · have hb' : v "cb" ≤ q := by omega
    rw [HoareProductFamilyChannels.label_above v true _ hsep hcb (bitWord_lt _ _) q hb',
      hzero q hb' hq]

theorem compute_on_superposition (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" (writer "dim" false) })
    (hpost : b.ensures = some { ket := family "dim" (writer "dim" true) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) = false)
    (C : BaseCom (v "dim"))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    c_eval C (superOf (v "dim") S α lab) =
      superOf (v "dim") S α (fun i ↦ label v true (canonical v "dim" (lab i))) := by
  have hin := superOf_congr_on (v "dim") S α
    (fun i ↦ label v false (canonical v "dim" (lab i))) lab
    (fun i hi q hq ↦ canonical_label_below v "dim" false (lab i) hsep (hpp i hi) q hq)
  rw [← hin]
  exact HoareProductFamilyConsume.compute_on_family b F c v hv hsep hfit hpre hpost
    S α (fun i ↦ canonical v "dim" (lab i)) (fun i _ ↦ canonical_mem v "dim" (lab i)) C row

theorem canonical_member (v : String → Nat) (f : Nat → Bool)
    (hkeep : HoareProductReleaseFamily.keepBase v ≤ v "cb")
    (hfresh : ∀ q, HoareProductReleaseFamily.keepBase v ≤ q →
      q < HoareProductReleaseConsume.endRecord v → f q = false) :
    HoareProductReleaseFamily.member v (canonical v "dim" f) = canonical v "dim" f := by
  apply Prod.ext
  · apply bitWord_congr
    intro q hq
    by_cases hr : HoareProductReleaseFamily.keepBase v ≤ q ∧
      q < HoareProductReleaseConsume.endRecord v
    · exact (HoareProductReleaseFamily.spect_record v _ q hr).trans
        (hfresh q hr.1 hr.2).symm
    · rw [HoareProductReleaseFamily.spect_outside v _ q hq hkeep (by
        change q < HoareProductReleaseFamily.keepBase v ∨
          HoareProductReleaseConsume.endRecord v ≤ q
        omega)]
      exact testBit_bitWord f (v "dim") q hq
  · rfl

theorem release_on_superposition (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfull : HoareProductReleaseFamily.keepBase v = v "cb")
    (hfit : HoareProductReleaseConsume.endRecord v ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput })
    (hpost : b.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", lab i (v "ppBase" + j) =
      ppUpto (canonical v "cb" (lab i)).2 j (v "k"))
    (hzero : ∀ i ∈ S, ∀ q, v "cb" ≤ q →
      q < HoareProductReleaseConsume.endRecord v → lab i q = false)
    (C : BaseCom (v "dim"))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    forgetRest (v "dim") (HoareProductReleaseConsume.records v)
      (c_eval C (superOf (v "dim") S α lab)) =
        forgetRest (v "dim") (HoareProductReleaseConsume.records v)
          (superOf (v "dim") S α (fun i ↦ label v false (canonical v "dim" (lab i)))) := by
  have step := HoareProductReleaseConsume.release_on_records b F c v hv hsep hcb hfull hfit
    hpre hpost S α (fun i ↦ canonical v "dim" (lab i))
    (fun i _ ↦ canonical_mem v "dim" (lab i)) C row
  have hm (computed : Bool) : superOf (v "dim") S α
      (fun i ↦ label v computed
        (HoareProductReleaseFamily.member v (canonical v "dim" (lab i)))) =
      superOf (v "dim") S α (fun i ↦ label v computed (canonical v "dim" (lab i))) := by
    apply superOf_congr_on
    intro i hi q hq
    rw [canonical_member v (lab i) hfull.le (by simpa only [hfull] using! hzero i hi)]
  have hin := superOf_congr_on (v "dim") S α
    (fun i ↦ label v true (canonical v "dim" (lab i))) lab
    (fun i hi q hq ↦ canonical_label_below v "dim" true (lab i) hsep (hpp i hi) q hq)
  rw [hm true, hm false, hin] at step
  exact step

#verify_clean canonical_member
#verify_clean canonical_mem
#verify_clean canonical_label_below
#verify_clean canonical_release_label
#verify_clean compute_on_superposition
#verify_clean release_on_superposition

end FormalRV.Audit.Gidney2025.HoareProductSuperpositionConsume
