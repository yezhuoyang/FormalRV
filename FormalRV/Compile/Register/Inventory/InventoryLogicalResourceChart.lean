import FormalRV.Compile.Register.Inventory.InventoryResourceBits
import FormalRV.Compile.Register.Cursor.CursorResourceSelection
import FormalRV.Compile.Register.Signed.SignedResourcePortChart

/-!
# Wire chart for the inventory's logical resource partition

This module shows that the actual inventory logical resource partition is a wire chart for every
selected resource slot. It defines the hidden coordinates `Hidden`, the chart index `index` (with
`index_apply` and the bit law `selected_bit`) and the resulting `WireObservationChart.Certificate`
`certificate`. All other inventory blocks and ambient logical wires are spectators;
`unselected_block` handles the blocks outside the selection.
-/

namespace FormalRV.Compile.InventoryLogicalResourceChart

open AddressedPauliMatrix TranslationValidation BlockEncoding PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax SystemTensorEmbedding

private theorem isolate_rest (P : Type) {left right : Nat}
    (σ : Equiv.Perm (Fin (left + right))) (a : Space P left) (b : Space P right) (i : Fin right) :
    BlockFamilyPermutation.coordinates P (left + right)
        (BlockFamilyPermutation.isolate P left right σ (a, b)) (σ (i.natAdd left)) =
      BlockFamilyPermutation.coordinates P right b i := by
  simp only [BlockFamilyPermutation.isolate, Equiv.trans_apply,
    BlockFamilyPermutation.relabel_coordinates, Equiv.symm_apply_apply]
  have he := BlockFamilyPermutation.split_right
    ((BlockFamilyPermutation.split P left right).symm (a, b)) i
  simpa only [Equiv.apply_symm_apply] using he.symm

private theorem isolate_outside (P : Type) {left right : Nat}
    (σ : Equiv.Perm (Fin (left + right))) (a b : Space P left) (rest : Space P right)
    (wire : Fin (left + right)) (outside : ∀ i : Fin left, σ (i.castAdd right) ≠ wire) :
    BlockFamilyPermutation.coordinates P (left + right)
        (BlockFamilyPermutation.isolate P left right σ (a, rest)) wire =
      BlockFamilyPermutation.coordinates P (left + right)
        (BlockFamilyPermutation.isolate P left right σ (b, rest)) wire := by
  obtain ⟨i, rfl⟩ := σ.surjective wire
  revert outside
  refine Fin.addCases ?_ ?_ i
  · intro i outside
    exact False.elim (outside i rfl)
  · intro i outside
    rw [isolate_rest, isolate_rest]

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)

theorem unselected_block (w : Nat) (a b : Space (Fin (2 ^ w)) (arity species))
    (rest : Space (Fin (2 ^ w)) ((addresses inventory).length - arity species))
    (port : Fin (addresses inventory).length)
    (outside : ∀ i, InventoryResourceSelection.block delivery i ≠ port) :
    BlockRegister.blockAt (InventoryResourceChart.blocks delivery w (a, rest)) port =
      BlockRegister.blockAt (InventoryResourceChart.blocks delivery w (b, rest)) port := by
  let dim := Nat.add_sub_of_le (InventoryResourceSelection.capacity delivery)
  have hp : port = finCongr dim ((finCongr dim).symm port) := rfl
  rw [InventoryResourceBits.blockAt_coordinates, InventoryResourceBits.blockAt_coordinates, hp]
  change BlockFamilyPermutation.coordinates _ _ (Equiv.cast (congrArg (Space (Fin (2 ^ w))) dim)
    _) (finCongr dim _) = BlockFamilyPermutation.coordinates _ _
      (Equiv.cast (congrArg (Space (Fin (2 ^ w))) dim) _) (finCongr dim _)
  rw [InventoryResourceBits.coordinates_cast, InventoryResourceBits.coordinates_cast]
  apply isolate_outside
  intro i hi
  apply outside i
  apply Fin.ext
  have he := InventoryResourceSelection.selected_block delivery i
  exact he.symm.trans (congrArg Fin.val hi)

abbrev Hidden := Space (Fin (2 ^ code.k)) ((addresses inventory).length - arity species) ×
  Fin (2 ^ (width - code.n * (addresses inventory).length))

def index :
    (Hidden (code := code) (width := width) (inventory := inventory) (species := species) ×
      Fin (2 ^ (code.k * arity species))) ≃
      Fin (2 ^ (code.k * (addresses inventory).length +
        (width - code.n * (addresses inventory).length))) :=
  (Equiv.prodCongr (Equiv.refl _) (BlockRegister.index code.k (arity species)).symm).trans
    (InventoryResourceChart.logicalPartition delivery).symm

theorem index_apply (h : Hidden (code := code) (width := width)
    (inventory := inventory) (species := species))
    (state : Space (Fin (2 ^ code.k)) (arity species)) :
    index delivery (h, BlockRegister.index code.k (arity species) state) =
      InventoryResourceChart.logical delivery ((state, h.1), h.2) := by
  simp [index, InventoryResourceChart.logicalPartition, InventoryResourceChart.rotate]

theorem selected_bit (resource : Space (Fin (2 ^ code.k)) (arity species))
    (rest : Space (Fin (2 ^ code.k)) ((addresses inventory).length - arity species))
    (extra : Fin (2 ^ (width - code.n * (addresses inventory).length)))
    (i : Fin (arity species)) (slot : Fin code.k) :
    finFunctionFinEquiv.symm (InventoryResourceChart.logical delivery ((resource, rest), extra))
        ((CursorResourceSelection.base delivery i slot).castAdd
          (width - code.n * (addresses inventory).length)) =
      finFunctionFinEquiv.symm (BlockRegister.blockAt resource i) slot := by
  change finFunctionFinEquiv.symm (paddingIndex _ _
    (BlockRegister.index _ _ (InventoryResourceChart.blocks delivery code.k (resource, rest)),
      extra))
      ((BlockRegister.wire _ _ (InventoryResourceSelection.block delivery i) slot).castAdd _) = _
  rw [PartialLogicalShadow.padding_low, BlockRegister.index_bit,
    InventoryResourceBits.selected_block]

def certificate : WireObservationChart.Certificate
    (CursorResourceSelection.resource delivery (width - code.n * (addresses inventory).length))
    (Hidden (code := code) (width := width) (inventory := inventory) (species := species)) where
  index := index delivery
  selected := by
    intro h a i
    obtain ⟨⟨port, slot⟩, rfl⟩ :=
      (InventoryPhysicalLayout.blockWires code.k (arity species)).surjective i
    obtain ⟨state, rfl⟩ := (BlockRegister.index code.k (arity species)).surjective a
    simp only [CursorResourceSelection.resource, CursorResourceSelection.ordered,
      Function.comp_apply, Equiv.symm_apply_apply]
    rw [index_apply, selected_bit, InventoryPhysicalLayout.blockWires_apply,
      BlockRegister.index_bit]
  inactive := by
    intro wire
    refine Fin.addCases ?_ ?_ wire
    · intro wire outside h a b
      obtain ⟨⟨port, slot⟩, rfl⟩ :=
        (InventoryPhysicalLayout.blockWires code.k (addresses inventory).length).surjective wire
      have hp : ∀ i, InventoryResourceSelection.block delivery i ≠ port := by
        intro i hi
        apply outside (InventoryPhysicalLayout.blockWires code.k (arity species) (i, slot))
        simp only [CursorResourceSelection.resource, CursorResourceSelection.ordered,
          Function.comp_apply, Equiv.symm_apply_apply]
        rw [InventoryPhysicalLayout.blockWires_apply]
        change (BlockRegister.wire _ _
          (InventoryResourceSelection.block delivery i) slot).castAdd _ = _
        rw [hi]
      change finFunctionFinEquiv.symm (paddingIndex _ _
        (BlockRegister.index _ _ (InventoryResourceChart.blocks delivery code.k
          ((BlockRegister.index code.k (arity species)).symm a, h.1)), h.2)) _ =
        finFunctionFinEquiv.symm (paddingIndex _ _
          (BlockRegister.index _ _ (InventoryResourceChart.blocks delivery code.k
            ((BlockRegister.index code.k (arity species)).symm b, h.1)), h.2)) _
      rw [PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_low,
        InventoryPhysicalLayout.blockWires_apply, BlockRegister.index_bit, BlockRegister.index_bit,
        unselected_block delivery code.k _ _ h.1 port hp]
    · intro wire outside h a b
      change finFunctionFinEquiv.symm (paddingIndex _ _ (_, h.2))
        (wire.natAdd (code.k * (addresses inventory).length)) =
        finFunctionFinEquiv.symm (paddingIndex _ _ (_, h.2))
          (wire.natAdd (code.k * (addresses inventory).length))
      rw [PartialLogicalShadow.padding_high, PartialLogicalShadow.padding_high]

#verify_clean index_apply
#verify_clean unselected_block
#verify_clean selected_bit
#verify_clean certificate

end FormalRV.Compile.InventoryLogicalResourceChart
