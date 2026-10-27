import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutPhysicalWeights

/-!
# Lookup graph inputs keep their information after X readout

This module shows that lookup graph inputs retain their distinguishing information after X readout when the
measured word is a function of a disjoint retained address (`graph_index_iff`). This concrete criterion
permits repeated family indices and preserves the exact uniform bound (`uniform_weight`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareXReadoutGraphRetain

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.Hoare (ValidState)
open FormalRV.QParamSpec.BasisRail (bitWord strideWires)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareReadoutContracts HoareXReadoutInstrument

theorem graph_index_iff (dim W base stride cb ab aw m : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (hafit : ab + aw ≤ dim)
    (had : ∀ i < aw, ∀ k < W, ab + i ≠ base + stride * k)
    (har : ∀ i < aw, ∀ k < W, ab + i ≠ cb + k)
    (word : Nat → Nat) (f g : BasisFn)
    (hf : ∀ k < W, f (base + stride * k) =
      (word (bitWord (fun i ↦ f (ab + i)) aw)).testBit k)
    (hg : ∀ k < W, g (base + stride * k) =
      (word (bitWord (fun i ↦ g (ab + i)) aw)).testBit k)
    (hr : ∀ k < W, f (cb + k) = g (cb + k)) :
    funbool_to_nat dim (branch base stride cb W m f) =
        funbool_to_nat dim (branch base stride cb W m g) ↔
      funbool_to_nat dim f = funbool_to_nat dim g := by
  constructor
  · intro he
    have he' := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ he
    have haddr : bitWord (fun i ↦ f (ab + i)) aw =
        bitWord (fun i ↦ g (ab + i)) aw := by
      apply FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr
      intro i hi
      have hh := he' (ab + i) (by omega)
      simpa only [branch_off _ _ _ _ _ _ _ (had i hi) (har i hi)] using hh
    exact (branch_index_iff dim base stride cb W m f g hst hsep (by
      intro k hk
      rw [hf k hk, hg k hk, haddr]) hr).mp he
  · intro he
    have he' := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ he
    exact (branch_index_iff dim base stride cb W m f g hst hsep
      (fun k hk ↦ he' _ (hdata k hk)) hr).mpr he

theorem uniform_weight (dim W base stride cb ab aw : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (hafit : ab + aw ≤ dim)
    (had : ∀ i < aw, ∀ k < W, ab + i ≠ base + stride * k)
    (har : ∀ i < aw, ∀ k < W, ab + i ≠ cb + k)
    (word : Nat → Nat) {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hr : ∀ x ∈ S, ∀ k < W, f x (cb + k) = false)
    (hf : ∀ x ∈ S, ∀ k < W, f x (base + stride * k) =
      (word (bitWord (fun i ↦ f x (ab + i)) aw)).testBit k)
    (hvalid : ValidState (superOf dim S a f)) (m : Fin (2 ^ W)) :
    bandReadsProb dim (strideWires cb 1 W) m.val
        (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) = 1 / (2 : ℂ) ^ W := by
  apply HoareXReadoutPhysicalWeights.uniform_weight dim W base stride cb
    hst hdata hrec hsep S a f hr m ?_ hvalid
  intro x hx y hy
  exact graph_index_iff dim W base stride cb ab aw m.val hst hdata hsep hafit had har
    word (f x) (f y) (hf x hx) (hf y hy) (fun k hk ↦ (hr x hx k hk).trans (hr y hy k hk).symm)

#verify_clean graph_index_iff
#verify_clean uniform_weight

end FormalRV.Audit.Gidney2025.HoareXReadoutGraphRetain
