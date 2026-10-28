import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance

/-!
# Product and release commands on spectator-scoped families

This module applies the existing lowered product and release commands to spectator-scoped writer families:
`prepared_family`, `compute_prepared`, `release_label`, `release_family` and `release_marginal`, with the
records `records`. These are preparation lemmas for the source rows, not implementations of a new source
row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductFamilyChannels

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Basis (mix)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open GidneyEkera2021.HoarePowerProductCoh (command whole_superposition)
open GidneyEkera2021.SemanticProof (relAct_clears_pp_at_every_k relAct_off)
open PPRelease (ppReleaseCom lamCZ wsum relW)

theorem member_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (computed : Bool) (p : Index)
    (hp : p ∈ indices v scope) :
    basisOf gDefsHere (F + 2) (context c p) (writer scope computed) (fun _ ↦ false) =
      label v computed p := by
  have hh := writer_basis F (context c p) (values v p) (context_values c v p hv)
    scope computed (by
      have hp' := (mem_indices v scope p).mp hp
      simpa [values, hsz, hsa] using hp'.1)
  simpa only [label, values] using hh

theorem prepared_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (computed : Bool) :
    PreparedState gDefsHere (F + 2) c (v "dim") { ket := family scope (writer scope computed) } =
      superOf (v "dim") (indices v scope) (amplitude c v scope) (label v computed) := by
  rw [family_density (F + 2) c v hv scope hsz hsa (writer scope computed)
    (by cases computed <;> rfl)]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (member_basis F c v hv scope hsz hsa computed)

theorem compute_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim") :
    c_eval (command (v "dim") (v "addrBase") (v "ppBase") (v "k"))
      (PreparedState gDefsHere (F + 2) c (v "dim")
        { ket := family "dim" (writer "dim" false) }) =
      PreparedState gDefsHere (F + 2) c (v "dim")
        { ket := family "dim" (writer "dim" true) } := by
  rw [prepared_family F c v hv "dim" (by decide) (by decide) false,
    prepared_family F c v hv "dim" (by decide) (by decide) true,
    whole_superposition _ _ _ _ hk hsep hfit]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p _ ↦ compute_label v p hk hsep)

theorem label_above (v : String → Nat) (computed : Bool) (p : Index)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (hz : p.1 < 2 ^ v "cb")
    (q : Nat) (hq : v "cb" ≤ q) : label v computed p q = false := by
  have hpow := Nat.two_pow_pos (v "k")
  rw [label_off v computed p q (fun j hj ↦ by omega)]
  rw [writeBits_stride_off (v "addrBase") 1 p.2 (v "k")
    (fun i ↦ p.1.testBit i) q (fun j hj ↦ by omega)]
  exact Nat.testBit_eq_false_of_lt
    (hz.trans_le (Nat.pow_le_pow_right (by decide) hq))

theorem release_label (v : String → Nat) (p : Index)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase") :
    LookupPP.relAct (v "k") (v "addrBase") (v "ppBase") (label v true p) =
      label v false p := by
  funext q
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [relAct_clears_pp_at_every_k _ _ _ p.2 j hsep _ hj
      (fun i hi ↦ label_product v true p i hi) (label_address v true p hsep),
      label_product v false p j hj]
    rfl
  · have hq : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
      intro j hj he
      exact hp ⟨j, hj, he⟩
    rw [relAct_off _ _ _ hsep _ q hp, label_off v true p q hq, label_off v false p q hq]

def records (v : String → Nat) : List Nat :=
  (List.range (wsum (relW (v "k")) (v "k"))).map (fun j ↦ v "cb" + j)

theorem release_family (v : String → Nat)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim") (α : Index → ℂ) :
    c_eval (ppReleaseCom (v "dim") (v "k") (v "addrBase") (v "ppBase") (v "cb") lamCZ)
      (superOf (v "dim") (indices v "cb") α (label v true)) =
      (1 / 2 : ℂ) ^ (records v).length • mix (v "dim") (records v)
        (superOf (v "dim") (indices v "cb") α (label v false)) := by
  have hwidth := PPRelease.wsum_relW_full (v "k")
  have hh := GidneyEkera2021.HoarePPReleaseCoh.release_superposition
    (v "dim") (v "k") (v "addrBase") (v "ppBase") (v "cb") hsep hcb (by omega)
    (indices v "cb") α (label v true) Prod.snd
    (fun p _ ↦ label_address v true p hsep)
    (fun p _ ↦ label_product v true p)
    (fun p hp j _ ↦ label_above v true p hsep hcb ((mem_indices v "cb" p).mp hp).1
      _ (by omega))
  rw [hh, FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p _ ↦ release_label v p hsep)]
  simp only [records, List.length_map, List.length_range]

theorem release_marginal (v : String → Nat)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (rs : List Nat) (hrs : ∀ q ∈ records v, q ∈ rs) (α : Index → ℂ) :
    forgetRest (v "dim") rs
      (c_eval (ppReleaseCom (v "dim") (v "k") (v "addrBase") (v "ppBase") (v "cb") lamCZ)
        (superOf (v "dim") (indices v "cb") α (label v true))) =
      forgetRest (v "dim") rs (superOf (v "dim") (indices v "cb") α (label v false)) := by
  rw [release_family v hsep hcb hfit α]
  exact FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix
    _ _ _ hrs _

#verify_clean member_basis
#verify_clean prepared_family
#verify_clean compute_prepared
#verify_clean label_above
#verify_clean release_label
#verify_clean release_family
#verify_clean release_marginal

end FormalRV.Audit.Gidney2025.HoareProductFamilyChannels
