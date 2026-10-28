import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame

/-!
# Product-release row with future fresh wires retained

This module consumes the local coherent product-release row while retaining future fresh wires: the records
`records` up to `endRecord`, `reset_family_above`, `command_avoids_future` and `release_on_records`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductReleaseConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open HoareProductFamilyConsume (ampCtx above release_on_family)

def endRecord (v : String → Nat) : Nat := v "cb" + (2 ^ v "k" - v "k" - 1)

def records (v : String → Nat) : List Nat :=
  (above (v "dim") (v "cb")).filter (fun q ↦ decide (q < endRecord v))

theorem records_mem (v : String → Nat) (hfit : endRecord v ≤ v "dim") (q : Nat) :
    q ∈ records v ↔ v "cb" ≤ q ∧ q < endRecord v := by
  simp only [records, above, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem reset_family_above (v : String → Nat)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (computed : Bool)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v "cb") (q : Nat)
    (hq : q < v "dim") (hge : v "cb" ≤ q) :
    c_eval (resetAt (v "dim") q)
      (superOf (v "dim") S α (fun i ↦ label v computed (canon i))) =
        superOf (v "dim") S α (fun i ↦ label v computed (canon i)) := by
  have hz (i : ι) (hi : i ∈ S) : label v computed (canon i) q = false :=
    HoareProductFamilyChannels.label_above v computed (canon i) hsep hcb
      ((mem_indices v "cb" _).mp (hcan i hi)).1 q hge
  have hu (i : ι) (hi : i ∈ S) :
      update (label v computed (canon i)) q false = label v computed (canon i) := by
    funext w
    by_cases he : w = q
    · subst w; simp [update, hz i hi]
    · simp [update, he, Ne.symm he]
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [c_eval_smul, HoareCascadeFamily.resetAt_outerOf _ q hq _ _
    ((hz i hi).trans (hz j hj).symm), hu i hi, hu j hj]

theorem command_avoids_future (v : String → Nat)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (q : Nat) (hq : endRecord v ≤ q) :
    ComAvoids q (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
      (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  have hpow := Nat.two_pow_pos (v "k")
  unfold endRecord at hq
  apply GidneyEkera2021.HoarePowerProductSupport.release_avoids
  · intro j hj; omega
  · intro j hj; omega
  · intro j hj; omega

theorem release_on_records (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfull : HoareProductReleaseFamily.keepBase v = v "cb")
    (hfit : endRecord v ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput })
    (hpost : b.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v "dim") (C : BaseCom (v "dim"))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    forgetRest (v "dim") (records v)
      (c_eval C (superOf (v "dim") S α
        (fun i ↦ label v true (HoareProductReleaseFamily.member v (canon i))))) =
        forgetRest (v "dim") (records v)
          (superOf (v "dim") S α
            (fun i ↦ label v false (HoareProductReleaseFamily.member v (canon i)))) := by
  exact release_on_family b F c v hv hsep hcb hfull hfit hpre hpost S α canon hcan C row

#verify_clean records_mem
#verify_clean reset_family_above
#verify_clean command_avoids_future
#verify_clean release_on_records

end FormalRV.Audit.Gidney2025.HoareProductReleaseConsume
