import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder

/-!
# Coherent power-product preparation

This module proves the coherent action of the power-product preparation `command` on arbitrary pairs and
finite superpositions (`inner_pair`, `outer_pair`, `whole_pair`, `whole_superposition`), with its action
`action` on the address and product bands (`action_bands`). The proof uses the gate actions, the two loops and
the arithmetic invariants of `PowerProduct` with the canonical Hoare range rule, and keeps off-diagonal pairs
rather than inferring coherence from basis densities. GidneyEkera2021's `HoarePowerProductCoh` shows that
`command` is the lowering of the parsed call; Gidney2025 and CainXu2026 use `command` for their own
`powerProduct` calls.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof

theorem inner_pair (dim ab pp i k s : Nat) (hi : i < k)
    (hsep : ab + k ≤ pp) (hdim : pp + 2 ^ k ≤ dim) (hs : 1 + s < 2 ^ i)
    (f g : Nat → Bool) :
    c_eval (ppInnerCom dim ab pp i s) (outerOf dim f g) =
      outerOf dim (ppInnerAct ab pp i s f) (ppInnerAct ab pp i s g) := by
  have hii : (2 : Nat) ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
  change uc_eval _ * outerOf dim f g * (uc_eval _).conjTranspose = _
  apply conj_outerOf_of_basisAction dim _ (ppInnerAct ab pp i s) ?_ f g
  intro v
  rw [← Gate.toUCom_CCX]
  exact gate_ccx_acts_on_basis dim _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) v

theorem outer_pair (dim ab pp k t : Nat) (ht : 1 + t < k)
    (hsep : ab + k ≤ pp) (hdim : pp + 2 ^ k ≤ dim) (f g : Nat → Bool) :
    c_eval (ppOuterCom dim ab pp t) (outerOf dim f g) =
      outerOf dim (ppOuterAct ab pp t f) (ppOuterAct ab pp t g) := by
  have hii : (2 : Nat) ^ (1 + t + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (2 : Nat) ^ (1 + t) + 2 ^ (1 + t) = 2 ^ (1 + t + 1) := by
    rw [pow_succ]; omega
  have h1 : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
  change c_eval _ (c_eval (Com.embedU (BaseUCom.CNOT _ _)) (outerOf dim f g)) = _
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact range_pair dim (ppInnerCom dim ab pp (1 + t)) (ppInnerAct ab pp (1 + t))
    (2 ^ (1 + t) - 1)
    (fun s hs ↦ inner_pair dim ab pp (1 + t) k s ht hsep hdim (by omega)) _ _

noncomputable abbrev command (dim ab pp k : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X pp))
    (Com.useq (Com.embedU (BaseUCom.CNOT ab (pp + 1)))
      ((List.range (k - 1)).foldl
        (fun acc t ↦ Com.useq acc (ppOuterCom dim ab pp t)) Com.cskip))

noncomputable abbrev action (ab pp k : Nat) (f : Nat → Bool) : Nat → Bool :=
  ppFold ab pp (k - 1) (ppPrefixAct ab pp f)

theorem whole_pair (dim ab pp k : Nat) (hk : 0 < k)
    (hsep : ab + k ≤ pp) (hdim : pp + 2 ^ k ≤ dim) (f g : Nat → Bool) :
    c_eval (command dim ab pp k) (outerOf dim f g) =
      outerOf dim (action ab pp k f) (action ab pp k g) := by
  have h1 : (1 : Nat) < 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hk
    omega
  change c_eval _ (c_eval (Com.embedU (BaseUCom.CNOT ab (pp + 1)))
    (c_eval (Com.embedU (BaseUCom.X pp)) (outerOf dim f g))) = _
  rw [embedU_X_pair dim pp (by omega), one_smul,
    embedU_CNOT_pair dim ab (pp + 1) (by omega) (by omega) (by omega), one_smul]
  exact range_pair dim (ppOuterCom dim ab pp) (ppOuterAct ab pp) (k - 1)
    (fun t ht ↦ outer_pair dim ab pp k t (by omega) hsep hdim) _ _

theorem whole_superposition {ι : Type} (dim ab pp k : Nat) (hk : 0 < k)
    (hsep : ab + k ≤ pp) (hdim : pp + 2 ^ k ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    c_eval (command dim ab pp k) (superOf dim S α F) =
      superOf dim S α (fun x ↦ action ab pp k (F x)) := by
  classical
  simp only [superOf, c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [whole_pair dim ab pp k hk hsep hdim]

theorem action_bands (ab pp k a : Nat) (hk : 0 < k) (hsep : ab + k ≤ pp)
    (f : Nat → Bool) (hz : ∀ s, s < 2 ^ k → f (pp + s) = false)
    (ha : ∀ j, j < k → f (ab + j) = a.testBit j) :
    (∀ s, s < 2 ^ k → action ab pp k f (pp + s) = ppUpto a s k) ∧
      (∀ j, j < k → action ab pp k f (ab + j) = a.testBit j) := by
  obtain ⟨hl, hh, haddr⟩ := ppPrefix_bands ab pp k a hk hsep f hz ha
  have h := ppFold_bands ab pp k a hsep (ppPrefixAct ab pp f) hl hh haddr
    (k - 1) (by omega)
  have he : k - 1 + 1 = k := by omega
  simpa only [he] using! And.intro h.1 h.2.2

#verify_clean inner_pair
#verify_clean outer_pair
#verify_clean whole_pair
#verify_clean action_bands

end FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh

namespace FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open HoarePowerProductCoh (command)
open SemanticProof (ppInnerCom ppOuterCom)

/-- The existing power-product command touches only its address and product registers. -/
theorem command_avoids (dim k ab pp q : Nat) (hk : 0 < k)
    (ha : ∀ j, j < k → q ≠ ab + j) (hp : ∀ s, s < 2 ^ k → q ≠ pp + s) :
    ComAvoids q (command dim ab pp k) := by
  have hpow : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (show (1 : Nat) ≤ 2 by omega) hk
  refine ComAvoids.useq
    (ComAvoids.embedU _ ((BaseUCom.fresh_X q pp).mp (by simpa using! hp 0 (by omega))))
    (ComAvoids.useq
      (ComAvoids.embedU _ ((BaseUCom.fresh_CNOT q ab (pp + 1)).mp
        ⟨by simpa using! ha 0 hk, hp 1 (by omega)⟩)) ?_)
  apply ComAvoids.foldl_range
  intro t ht
  have hi : 1 + t < k := by omega
  have hle : 2 ^ ((1 + t) + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (show (1 : Nat) ≤ 2 by omega) hi
  have hp2 : 2 ^ (1 + t) + 2 ^ (1 + t) = 2 ^ ((1 + t) + 1) := by
    rw [pow_succ]; omega
  refine ComAvoids.useq
    (ComAvoids.embedU _ ((BaseUCom.fresh_CNOT q (ab + (1 + t))
      (pp + 2 ^ (1 + t))).mp
        ⟨ha _ hi, hp _ (by have := Nat.one_le_two_pow (n := 1 + t); omega)⟩)) ?_
  apply ComAvoids.foldl_range
  intro s hs
  exact ComAvoids.embedU _ ((BaseUCom.fresh_CCX q (pp + (1 + s)) (ab + (1 + t))
    (pp + (1 + s) + 2 ^ (1 + t))).mp
      ⟨hp _ (by omega), ha _ hi, by
        simpa only [Nat.add_assoc] using! (hp (1 + s + 2 ^ (1 + t)) (by omega))⟩)

#verify_clean command_avoids

end FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport
