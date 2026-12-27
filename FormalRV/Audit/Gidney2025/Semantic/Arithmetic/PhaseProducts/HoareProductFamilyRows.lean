import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyFootprint

/-!
# Local quantum rows for the coherent product families

This module proves local quantum rows for the coherent product families, parameterized by source-field
equality: `compute_preparedAt`, `compute_blockAt`, `release_preparedAt`, `release_blockAt` and
`spectator_release_blockAt`. No `SpecBlock` is built here; binding the parsed fields is left to the source
modules.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductFamilyRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (family writer)
open HoareProductFamilyChannels (compute_prepared records)
open HoareProductFamilyFootprint (family_mem_bounded release_input_mem release_avoids_unnamed)
open GidneyEkera2021.HoarePowerProductCoh (command)

theorem compute_preparedAt (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" (writer "dim" false) })
    (hpost : b.ensures = some { ket := family "dim" (writer "dim" true) }) :
    PreparedAt b gDefsHere (F + 2) c (v "dim")
      (command (v "dim") (v "addrBase") (v "ppBase") (v "k")) := by
  rintro rho ⟨pre, hp, rfl⟩
  have he : pre = { ket := family "dim" (writer "dim" false) } :=
    Option.some.inj (hp.symm.trans hpre)
  subst pre
  have hh := congrArg
    (forgetRest (v "dim") (restWires (v "dim")
      (Ket.wires gDefsHere (F + 2) c (family "dim" (writer "dim" true)))))
    (compute_prepared F c v hv hk hsep hfit)
  simpa only [postHolds, hpre, hpost, Assertion.asWriter, family, PreparedState,
    Assertion.toVec] using! hh

theorem compute_blockAt (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" (writer "dim" false) })
    (hpost : b.ensures = some { ket := family "dim" (writer "dim" true) }) :
    BlockAt b gDefsHere (F + 2) c (v "dim")
      (command (v "dim") (v "addrBase") (v "ppBase") (v "k")) := by
  apply PreparedAt.block_of_avoids b gDefsHere (F + 2) c _
    { ket := family "dim" (writer "dim" false) }
    { ket := family "dim" (writer "dim" true) } hpre hpost rfl rfl
  · intro q hq
    apply (family_mem_bounded (F + 2) c v hv "dim" (by decide) (by decide)
      false hsep hfit q).mpr
    exact (family_mem_bounded (F + 2) c v hv "dim" (by decide) (by decide)
      true hsep hfit q).mp hq
  · intro q hq
    have hlt := List.mem_range.mp (List.mem_filter.mp hq).1
    have hn := of_decide_eq_true (List.mem_filter.mp hq).2
    exact (hn ((family_mem_bounded (F + 2) c v hv "dim" (by decide) (by decide)
      false hsep hfit q).mpr hlt)).elim
  · exact compute_preparedAt b F c v hv hk hsep hfit hpre hpost

theorem release_preparedAt (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (hpre : b.assumes = some { ket := family "cb" HoareProductReleaseFamily.input })
    (hpost : b.ensures = some { ket := family "cb" (writer "cb" false) }) :
    PreparedAt b gDefsHere (F + 2) c (v "dim")
      (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  let rs := restWires (v "dim")
    (Ket.wires gDefsHere (F + 2) c (family "cb" (writer "cb" false)))
  have hrs : ∀ q ∈ records v, q ∈ rs := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj := List.mem_range.mp hj
    have hw := PPRelease.wsum_relW_full (v "k")
    simp only [rs, restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [family_mem_bounded (F + 2) c v hv "cb" (by decide) (by decide) false hsep hcb]
    omega
  have hh := HoareProductReleaseFamily.release_prepared F c v hv hsep hcb hfit rs hrs
  rintro rho ⟨pre, hp, rfl⟩
  have he : pre = { ket := family "cb" HoareProductReleaseFamily.input } :=
    Option.some.inj (hp.symm.trans hpre)
  subst pre
  simpa only [postHolds, hpre, hpost, Assertion.asWriter, family, PreparedState,
    Assertion.toVec, rs] using! hh

theorem release_blockAt (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (hpre : b.assumes = some { ket := family "cb" HoareProductReleaseFamily.input })
    (hpost : b.ensures = some { ket := family "cb" (writer "cb" false) }) :
    BlockAt b gDefsHere (F + 2) c (v "dim")
      (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  apply PreparedAt.block_of_avoids b gDefsHere (F + 2) c _
    { ket := family "cb" HoareProductReleaseFamily.input }
    { ket := family "cb" (writer "cb" false) } hpre hpost rfl rfl
  · intro q hq
    apply (release_input_mem (F + 2) c v hv hsep hcb q).mpr
    have hh := (family_mem_bounded (F + 2) c v hv "cb" (by decide) (by decide)
      false hsep hcb q).mp hq
    omega
  · exact release_avoids_unnamed (F + 2) c v hv hsep hcb
  · exact release_preparedAt b F c v hv hsep hcb hfit hpre hpost

#verify_clean compute_preparedAt
#verify_clean compute_blockAt
#verify_clean release_preparedAt
#verify_clean release_blockAt

/-- The release assertion names every input wire and forgets only its own records. -/
theorem spectator_release_blockAt (b : SpecBlock) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ HoareProductReleaseFamily.keepBase v)
    (hkeep : HoareProductReleaseFamily.keepBase v ≤ v "cb")
    (hfit : HoareProductReleaseFamily.endRecord v ≤ v "dim")
    (hpre : b.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput })
    (hpost : b.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) }) :
    BlockAt b gDefsHere (F + 2) c (v "dim")
      (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  have hi := HoareProductFamilyFootprint.spectator_input_mem (F + 2) c v hv hsep hcb hkeep hfit
  have ho := HoareProductFamilyFootprint.spectator_output_mem
    (F + 2) c v hv false hsep hcb hkeep hfit
  have hce : v "cb" ≤ HoareProductReleaseFamily.endRecord v := Nat.le_add_right _ _
  apply PreparedAt.block_of_avoids b gDefsHere (F + 2) c _
    { ket := family "dim" HoareProductReleaseFamily.spectatorInput }
    { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) }
    hpre hpost rfl rfl
  · intro q hq
    rw [hi]
    have hh := (ho q).mp hq
    omega
  · intro q hq
    have hn := of_decide_eq_true (List.mem_filter.mp hq).2
    have hd := List.mem_range.mp (List.mem_filter.mp hq).1
    have hr : HoareProductReleaseFamily.keepBase v ≤ q ∧ q < v "cb" := by rw [hi] at hn; omega
    have hp := Nat.two_pow_pos (v "k")
    apply GidneyEkera2021.HoarePowerProductSupport.release_avoids
    · intro j hj; omega
    · intro j hj; omega
    · intro j hj; omega
  · let rs := restWires (v "dim") (Ket.wires gDefsHere (F + 2) c
      (family "dim" (HoareProductReleaseFamily.spectatorOutput false)))
    have hrs : ∀ q ∈ records v, q ∈ rs := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj := List.mem_range.mp hj
      have hw := PPRelease.wsum_relW_full (v "k")
      have hfit' := hfit
      unfold HoareProductReleaseFamily.endRecord at hfit'
      simp only [rs, restWires, List.mem_filter, List.mem_range, decide_eq_true_eq, ho]
      unfold HoareProductReleaseFamily.endRecord
      omega
    have hh := HoareProductReleaseFamily.spectator_release_prepared
      F c v hv hsep hcb hkeep hfit rs hrs
    rintro rho ⟨pre, hp, rfl⟩
    have he : pre = { ket := family "dim" HoareProductReleaseFamily.spectatorInput } :=
      Option.some.inj (hp.symm.trans hpre)
    subst pre
    simpa only [postHolds, hpre, hpost, Assertion.asWriter, family, PreparedState,
      Assertion.toVec, rs] using! hh

#verify_clean spectator_release_blockAt

end FormalRV.Audit.Gidney2025.HoareProductFamilyRows
