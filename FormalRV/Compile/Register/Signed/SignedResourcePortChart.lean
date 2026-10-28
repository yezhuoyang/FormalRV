import FormalRV.Compile.Register.Signed.SignedResourceOrder
import FormalRV.Compile.Register.WireObservationChart

/-!
# Signed resource port chart on logical slot zero

This module shows that the signed resource chart keeps precisely logical slot zero of each block. It
defines the selected `ports`, the chart `index` and the wire-observation `certificate`, and proves
`prepared_index`; `logical_other` and `block_other` show that all other logical slots are hidden. The
source-facing CCZ bits use the proved little-endian order of `SignedResourceOrder`.
-/

namespace FormalRV.Compile.SignedResourcePortChart

open PreparationExecution SystemTensorEmbedding SystemTensorPermutation
open FormalRV.QParamPPM

theorem logical_other {k : Nat} (hk : 0 < k) (h : Fin (2 ^ (k - 1))) (a b : Fin 2)
    (slot : Fin k) (nonzero : slot.val ≠ 0) :
    finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk (h, a)) slot =
      finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk (h, b)) slot := by
  have he : 1 + (k - 1) = k := by omega
  have hi (l : Fin 2) : SignedResourceObservation.logicalSplit hk (h, l) =
      finCongr (congrArg (2 ^ ·) he) (paddingIndex 1 (k - 1) (l, h)) := by
    apply Fin.ext
    exact (paddingIndex_val 1 (k - 1) l h).symm
  let i : Fin (k - 1) := ⟨slot.val - 1, by have hs := slot.isLt; omega⟩
  have hs : slot = finCongr he (i.natAdd 1) := by apply Fin.ext; dsimp [i]; omega
  rw [hi a, hi b, hs, InventoryBlockChart.cast_bit, InventoryBlockChart.cast_bit,
    PartialLogicalShadow.padding_high, PartialLogicalShadow.padding_high]

theorem block_other {k : Nat} (hk : 0 < k) (species : MagicSpecies)
    (hidden : SignedResourceChart.Hidden k species) (a b : Fin (2 ^ arity species))
    (port : Fin (arity species)) (slot : Fin k) (nonzero : slot.val ≠ 0) :
    finFunctionFinEquiv.symm
        (BlockRegister.blockAt (SignedResourceChart.logical hk species (hidden, a)) port) slot =
      finFunctionFinEquiv.symm
        (BlockRegister.blockAt (SignedResourceChart.logical hk species (hidden, b)) port) slot := by
  cases species with
  | tState | yState =>
    have hi : port = (0 : Fin 1) :=
      (show ∀ a b : Fin 1, a = b from fun _ _ ↦ Subsingleton.elim _ _) _ _
    subst port
    exact logical_other hk _ _ _ slot nonzero
  | cczState =>
    fin_cases port <;> exact logical_other hk _ _ _ slot nonzero

def ports {k : Nat} (hk : 0 < k) (species : MagicSpecies) (i : Fin (arity species)) :
    Fin (k * arity species) := InventoryPhysicalLayout.blockWires k (arity species) (i, ⟨0, hk⟩)

theorem wire {k count : Nat} (i : Fin count) (slot : Fin k) :
    InventoryPhysicalLayout.blockWires k count (i, slot) = BlockRegister.wire k count i slot := by
  apply Fin.ext
  simp [InventoryPhysicalLayout.blockWires, BlockRegister.wire, finProdFinEquiv_apply_val,
    Nat.add_comm]

def index {k : Nat} (hk : 0 < k) (species : MagicSpecies) :
    (SignedResourceChart.Hidden k species × Fin (2 ^ arity species)) ≃
      Fin (2 ^ (k * arity species)) :=
  (Equiv.prodCongr (Equiv.refl _) (basisPerm (SignedResourceOrder.order species)).symm).trans
    ((SignedResourceChart.logical hk species).trans (BlockRegister.index k (arity species)))

def certificate {k : Nat} (hk : 0 < k) (species : MagicSpecies) :
    WireObservationChart.Certificate (ports hk species) (SignedResourceChart.Hidden k species) where
  index := index hk species
  selected := by
    intro h a i
    have he := congrArg (fun s ↦ finFunctionFinEquiv.symm s i)
      (SignedResourceOrder.read_logical hk species h
        ((basisPerm (SignedResourceOrder.order species)).symm a))
    simp only [SignedResourceOrder.read, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at he
    change finFunctionFinEquiv.symm (BlockRegister.index k (arity species)
      (SignedResourceChart.logical hk species
        (h, (basisPerm (SignedResourceOrder.order species)).symm a))) (ports hk species i) = _
    rw [ports, wire, BlockRegister.index_bit]
    exact he
  inactive := by
    intro slot outside h a b
    obtain ⟨⟨port, localSlot⟩, rfl⟩ :=
      (InventoryPhysicalLayout.blockWires k (arity species)).surjective slot
    have nonzero : localSlot.val ≠ 0 := by
      intro hn
      have hz : localSlot = ⟨0, hk⟩ := Fin.ext hn
      exact outside port (by rw [hz]; rfl)
    change finFunctionFinEquiv.symm (BlockRegister.index k (arity species)
      (SignedResourceChart.logical hk species
        (h, (basisPerm (SignedResourceOrder.order species)).symm a))) _ =
      finFunctionFinEquiv.symm (BlockRegister.index k (arity species)
        (SignedResourceChart.logical hk species
          (h, (basisPerm (SignedResourceOrder.order species)).symm b))) _
    rw [wire, BlockRegister.index_bit, BlockRegister.index_bit]
    exact block_other hk species h _ _ port localSlot nonzero

theorem prepared_index {k : Nat} (hk : 0 < k) (species : MagicSpecies)
    (hidden : SignedResourceChart.Hidden k species) (r : Fin (2 ^ (k * arity species))) :
    EncodedResourceReset.prepared hidden (ket species)
        (((SignedResourceChart.logical hk species).trans
          (BlockRegister.index k (arity species))).symm r) =
      EncodedResourceReset.prepared hidden (ket species) ((index hk species).symm r) := by
  obtain ⟨⟨h, j⟩, rfl⟩ :=
    ((SignedResourceChart.logical hk species).trans
      (BlockRegister.index k (arity species))).surjective r
  simp only [index, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm,
    Equiv.refl_apply]
  simp only [EncodedResourceReset.prepared, MagicStatePermutation.ket_invariant]

#verify_clean prepared_index
#verify_clean logical_other
#verify_clean block_other
#verify_clean wire
#verify_clean certificate

end FormalRV.Compile.SignedResourcePortChart
