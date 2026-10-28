import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSpectatorConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume

/-!
# Release contract at full spectator scope

This module proves `release_on_action`: the release contract on arbitrary finite families at full spectator
scope. Only the release's own measurement band must be fresh; future wires (`future`) may be entangled with
the address and product tree, and all their cross terms are retained (`input_below`, `output_below`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductSpectatorAction

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (label label_product label_off)
open HoareProductSuperpositionConsume (canonical canonical_mem canonical_label_below)
open HoareProductReleaseConsume (endRecord records records_mem)
open GidneyEkera2021.SemanticProof (ppUpto relAct_clears_pp_at_every_k relAct_off)
open LookupPP (relAct)

def future (v : String → Nat) : List Nat :=
  (List.range (v "dim")).filter (fun q ↦ decide (endRecord v ≤ q))

theorem future_mem (v : String → Nat) (q : Nat) :
    q ∈ future v ↔ q < v "dim" ∧ endRecord v ≤ q := by simp [future]

section Labels
variable (v : String → Nat) (f : Nat → Bool)
  (hsep : v "addrBase" + v "k" ≤ v "ppBase")
  (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
  (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) =
    ppUpto (canonical v "cb" f).2 j (v "k"))
  (hfresh : ∀ q, v "cb" ≤ q → q < endRecord v → f q = false)

include hsep hcb hpp hfresh

theorem input_below (q : Nat) (hq : q < endRecord v) :
    label v true (canonical v "cb" f) q = f q := by
  by_cases hb : q < v "cb"
  · exact canonical_label_below v "cb" true f hsep hpp q hb
  · have hb' : v "cb" ≤ q := by omega
    rw [HoareProductFamilyChannels.label_above v true _ hsep hcb (bitWord_lt _ _) q hb',
      hfresh q hb' hq]

theorem output_below (q : Nat) (hq : q < endRecord v) :
    label v false (canonical v "cb" f) q =
      relAct (v "k") (v "addrBase") (v "ppBase") f q := by
  have ha (j : Nat) (hj : j < v "k") :
      f (v "addrBase" + j) = (canonical v "cb" f).2.testBit j :=
    (testBit_bitWord (fun i ↦ f (v "addrBase" + i)) (v "k") j hj).symm
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [label_product v false _ j hj,
      relAct_clears_pp_at_every_k _ _ _ (canonical v "cb" f).2 j hsep f hj hpp ha]
    rfl
  · have ho : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
      intro j hj he
      exact hp ⟨j, hj, he⟩
    rw [relAct_off _ _ _ hsep f q hp, label_off v false _ q ho,
      ← label_off v true _ q ho]
    exact input_below v f hsep hcb hpp hfresh q hq

end Labels

theorem release_on_action (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : endRecord v ≤ v "dim") (C : BaseCom (v "dim"))
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2) c (v "dim") C)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", f i (v "ppBase" + j) =
      ppUpto (canonical v "cb" (f i)).2 j (v "k"))
    (hfresh : ∀ i ∈ S, ∀ q, v "cb" ≤ q → q < endRecord v → f i q = false) :
    forgetRest (v "dim") (records v) (c_eval C (superOf (v "dim") S a f)) =
      forgetRest (v "dim") (records v) (superOf (v "dim") S a
        (fun i ↦ relAct (v "k") (v "addrBase") (v "ppBase") (f i))) := by
  exact HoareProductActionConsume.release_on_action F c v hv hsep hcb hfit
    S a f hpp hfresh C row

#verify_clean future_mem
#verify_clean input_below
#verify_clean output_below
#verify_clean release_on_action

end FormalRV.Audit.Gidney2025.HoareProductSpectatorAction
