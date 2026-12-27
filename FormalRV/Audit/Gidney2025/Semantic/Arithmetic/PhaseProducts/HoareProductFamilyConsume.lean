import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyFootprint
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# Local product rows on finite coherent families

This module consumes supplied local product rows on finite coherent families, preserving repeated-label
interference: the fiber amplitude `fiberAmp` and the prepared family, then `compute_on_family`,
`release_on_marginal` and `release_on_family`. Parsed field equalities and guard and binder instantiation
remain with the source callers.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductFamilyConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open HoareProductFamilyFootprint (family_mem_bounded)
open HoareConstAddConsume (superOf_reindex)

def ampCtx (c : Ctx) (g : Nat → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

noncomputable def fiberAmp (v : String → Nat) (scope : String) {ι : Type}
    (S : Finset ι) (α : ι → ℂ) (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode v scope (canon i) = m), α i

theorem fiberAmp_encode (v : String → Nat) (scope : String) {ι : Type}
    (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v scope) (p : Index) (hp : p ∈ indices v scope) :
    fiberAmp v scope S α canon (encode v scope p) =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective v scope _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

theorem prepared_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (w : Writer) (hw : isBasisWriter w = true)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v scope) (lab : ι → Nat → Bool)
    (hlab : ∀ i ∈ S, basisOf gDefsHere F
      (context (ampCtx c (fiberAmp v scope S α canon)) (canon i)) w (fun _ ↦ false) = lab i) :
    PreparedState gDefsHere F (ampCtx c (fiberAmp v scope S α canon)) (v "dim")
      { ket := family scope w } = superOf (v "dim") S α lab := by
  rw [family_density F (ampCtx c (fiberAmp v scope S α canon)) v hv scope hsz hsa w hw]
  rw [superOf_reindex (v "dim") S (indices v scope) α lab
    (fun p ↦ basisOf gDefsHere F (context (ampCtx c (fiberAmp v scope S α canon)) p)
      w (fun _ ↦ false)) canon hcan hlab]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change (ampCtx c (fiberAmp v scope S α canon)).lookupAmp "α" (encode v scope p) = _
  simp only [ampCtx, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true]
  exact fiberAmp_encode v scope S α canon hcan p hp

def above (dim base : Nat) : List Nat :=
  (List.range dim).filter (fun q ↦ decide (base ≤ q))

theorem rest_output (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (computed : Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v scope) :
    restWires (v "dim") (Ket.wires gDefsHere F c (family scope (writer scope computed))) =
      above (v "dim") (v scope) := by
  simp only [restWires, above]
  apply List.filter_congr
  intro q _
  simp only [family_mem_bounded F c v hv scope hsz hsa computed hsep hfit q, not_lt]

theorem compute_on_family (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" (writer "dim" false) })
    (hpost : b.ensures = some { ket := family "dim" (writer "dim" true) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v "dim") (C : BaseCom (v "dim"))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    c_eval C (superOf (v "dim") S α (fun i ↦ label v false (canon i))) =
      superOf (v "dim") S α (fun i ↦ label v true (canon i)) := by
  let cc := ampCtx c (fiberAmp v "dim" S α canon)
  have hp (computed : Bool) : PreparedState gDefsHere (F + 2) cc (v "dim")
      { ket := family "dim" (writer "dim" computed) } =
        superOf (v "dim") S α (fun i ↦ label v computed (canon i)) := by
    apply prepared_family (F + 2) c v hv "dim" (by decide) (by decide) _
      (by cases computed <;> rfl) S α canon hcan
    intro i hi
    exact HoareProductFamilyChannels.member_basis F cc v hv "dim" (by decide)
      (by decide) computed (canon i) (hcan i hi)
  have hin : AssertionHolds gDefsHere (F + 2) cc (v "dim") b.assumes
      (superOf (v "dim") S α (fun i ↦ label v false (canon i))) := by
    rw [hpre]
    apply satisfiesKetStab_of_eq
    exact (hp false).symm
  have he := row (fiberAmp v "dim" S α canon) _ hin
  rw [hpost] at he
  change forgetRest _ (restWires _ (Ket.wires _ _ cc _)) _ =
    forgetRest _ (restWires _ (Ket.wires _ _ cc _)) (PreparedState _ _ cc _ _) at he
  rw [rest_output _ cc v hv "dim" (by decide) (by decide) true hsep hfit, hp true] at he
  have hz : above (v "dim") (v "dim") = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    simp only [above, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    omega
  simpa only [hz, forgetRest_nil] using! he

theorem release_on_marginal (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ HoareProductReleaseFamily.keepBase v)
    (hkeep : HoareProductReleaseFamily.keepBase v ≤ v "cb")
    (hfit : HoareProductReleaseFamily.endRecord v ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput })
    (hpost : b.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v "dim") (C : BaseCom (v "dim"))
    (ρ : DensityMat (v "dim"))
    (hρ : forgetRest (v "dim") ((above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
      (fun q ↦ decide (q < v "cb"))) ρ =
      forgetRest (v "dim") ((above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
        (fun q ↦ decide (q < v "cb"))) (superOf (v "dim") S α
          (fun i ↦ label v true (HoareProductReleaseFamily.member v (canon i)))))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    forgetRest (v "dim") ((above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
      (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)))
      (c_eval C ρ) =
    forgetRest (v "dim") ((above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
      (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)))
      (superOf (v "dim") S α
        (fun i ↦ label v false (HoareProductReleaseFamily.member v (canon i)))) := by
  let cc := ampCtx c (fiberAmp v "dim" S α canon)
  have hin : PreparedState gDefsHere (F + 2) cc (v "dim")
      { ket := family "dim" HoareProductReleaseFamily.spectatorInput } =
        superOf (v "dim") S α
          (fun i ↦ label v true (HoareProductReleaseFamily.member v (canon i))) := by
    apply prepared_family (F + 2) c v hv "dim" (by decide) (by decide) _ rfl S α canon hcan
    intro i hi
    exact HoareProductReleaseFamily.spectator_input_basis F cc v hv hsep hcb hkeep hfit (canon i)
  have hout : PreparedState gDefsHere (F + 2) cc (v "dim")
      { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) } =
        superOf (v "dim") S α
          (fun i ↦ label v false (HoareProductReleaseFamily.member v (canon i))) := by
    apply prepared_family (F + 2) c v hv "dim" (by decide) (by decide) _ rfl S α canon hcan
    intro i hi
    exact HoareProductReleaseFamily.spectator_member_basis F cc v hv false (canon i) hkeep hfit
  have ha : AssertionHolds gDefsHere (F + 2) cc (v "dim") b.assumes
      ρ := by
    rw [hpre]
    change forgetRest _ (restWires _ (Ket.wires _ _ cc _)) ρ =
      forgetRest _ (restWires _ (Ket.wires _ _ cc _)) (PreparedState _ _ cc _ _)
    rw [hin]
    have hr : restWires (v "dim") (Ket.wires gDefsHere (F + 2) cc
        (family "dim" HoareProductReleaseFamily.spectatorInput)) =
        (above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
          (fun q ↦ decide (q < v "cb")) := by
      simp only [restWires, above, List.filter_filter]
      apply List.filter_congr
      intro q hq
      have hq := List.mem_range.mp hq
      apply Bool.eq_iff_iff.mpr
      simp only [HoareProductFamilyFootprint.spectator_input_mem
        (F + 2) cc v hv hsep hcb hkeep hfit q, decide_eq_true_eq, Bool.and_eq_true]
      omega
    rw [hr]
    exact hρ
  have he := row (fiberAmp v "dim" S α canon) _ ha
  rw [hpost] at he
  change forgetRest _ (restWires _ (Ket.wires _ _ cc _)) _ =
    forgetRest _ (restWires _ (Ket.wires _ _ cc _)) (PreparedState _ _ cc _ _) at he
  have hr : restWires (v "dim") (Ket.wires gDefsHere (F + 2) cc
      (family "dim" (HoareProductReleaseFamily.spectatorOutput false))) =
      (above (v "dim") (HoareProductReleaseFamily.keepBase v)).filter
        (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)) := by
    simp only [restWires, above, List.filter_filter]
    apply List.filter_congr
    intro q hq
    have hq := List.mem_range.mp hq
    apply Bool.eq_iff_iff.mpr
    simp only [HoareProductFamilyFootprint.spectator_output_mem
      (F + 2) cc v hv false hsep hcb hkeep hfit q, decide_eq_true_eq, Bool.and_eq_true]
    omega
  rw [hr, hout] at he
  exact he

theorem release_on_family (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfull : HoareProductReleaseFamily.keepBase v = v "cb")
    (hfit : HoareProductReleaseFamily.endRecord v ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput })
    (hpost : b.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) })
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v "dim") (C : BaseCom (v "dim"))
    (row : ∀ g, BlockAt b gDefsHere (F + 2) (ampCtx c g) (v "dim") C) :
    forgetRest (v "dim") ((above (v "dim") (v "cb")).filter
      (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)))
      (c_eval C (superOf (v "dim") S α
        (fun i ↦ label v true (HoareProductReleaseFamily.member v (canon i))))) =
    forgetRest (v "dim") ((above (v "dim") (v "cb")).filter
      (fun q ↦ decide (q < HoareProductReleaseFamily.endRecord v)))
      (superOf (v "dim") S α
        (fun i ↦ label v false (HoareProductReleaseFamily.member v (canon i)))) := by
  have hp : v "ppBase" + 2 ^ v "k" ≤ HoareProductReleaseFamily.keepBase v := by
    simpa only [hfull] using! hcb
  have hm : HoareProductReleaseFamily.keepBase v ≤ v "cb" := hfull.le
  have hh := release_on_marginal b F c v hv hsep hp hm hfit hpre hpost S α canon hcan C
    (superOf (v "dim") S α
      (fun i ↦ label v true (HoareProductReleaseFamily.member v (canon i)))) rfl row
  simpa only [hfull] using! hh

#verify_clean fiberAmp_encode
#verify_clean prepared_family
#verify_clean rest_output
#verify_clean compute_on_family
#verify_clean release_on_marginal
#verify_clean release_on_family

end FormalRV.Audit.Gidney2025.HoareProductFamilyConsume
