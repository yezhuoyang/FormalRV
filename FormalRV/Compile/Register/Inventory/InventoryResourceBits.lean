import FormalRV.Compile.Register.Inventory.InventoryResourceChart

/-!
# Regrouped physical resource matches the emitted band bit for bit

This module proves that the regrouped physical resource is exactly the emitted band, bit for bit. It
defines the resource wire map `wire` (located by `wire_exact`) and proves the bit law `selected_bit`
from `blockAt_coordinates`, `coordinates_cast` and `selected_block`. This also checks the ordering
within a joint resource independently of the inventory declaration order.
-/

namespace FormalRV.Compile.InventoryResourceBits

open AddressedPauliMatrix TranslationValidation BlockEncoding InventoryResourceChart
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax PreparationExecution

theorem blockAt_coordinates (w count : Nat) (state : Space (Fin (2 ^ w)) count)
    (i : Fin count) :
    BlockRegister.blockAt state i = BlockFamilyPermutation.coordinates _ count state i := by
  induction count with
  | zero => exact Fin.elim0 i
  | succ count ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · exact ih state.2 j

theorem coordinates_cast (P : Type) {a b : Nat} (h : a = b)
    (state : Space P a) (i : Fin a) :
    BlockFamilyPermutation.coordinates P b (Equiv.cast (congrArg (Space P) h) state)
        (finCongr h i) = BlockFamilyPermutation.coordinates P a state i := by
  subst b
  rfl

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)

theorem selected_block (w : Nat) (resource : Space (Fin (2 ^ w)) (arity species))
    (rest : Space (Fin (2 ^ w)) ((addresses inventory).length - arity species))
    (i : Fin (arity species)) :
    BlockRegister.blockAt (blocks delivery w (resource, rest))
        (InventoryResourceSelection.block delivery i) = BlockRegister.blockAt resource i := by
  let hd := Nat.add_sub_of_le (InventoryResourceSelection.capacity delivery)
  have hi : InventoryResourceSelection.block delivery i = finCongr hd
      ((InventoryResourceSelection.permutation delivery).permutation
        (i.castAdd ((addresses inventory).length - arity species))) := by
    apply Fin.ext
    exact (InventoryResourceSelection.selected_block delivery i).symm
  rw [blockAt_coordinates, blockAt_coordinates, hi]
  change BlockFamilyPermutation.coordinates _ _
    (Equiv.cast (congrArg (Space (Fin (2 ^ w))) hd) _)
      (finCongr hd _) = _
  rw [coordinates_cast]
  exact BlockFamilyPermutation.isolate_selected _ resource rest i

def wire (layout : layoutValid width code.n place inventory = true)
    (i : Fin (arity species)) (slot : Fin code.n) : Fin width :=
  InventoryPhysicalLayout.selected width code.n place inventory layout
    (InventoryResourceSelection.block delivery i, slot)

theorem wire_exact (layout : layoutValid width code.n place inventory = true)
    (i : Fin (arity species)) (slot : Fin code.n) :
    (wire delivery layout i slot).val = place (family, band.1 + i.val) slot.val := by
  simp only [wire, InventoryPhysicalLayout.selected, InventoryResourceSelection.block_exact]

theorem selected_bit (layout : layoutValid width code.n place inventory = true)
    (resource : Space (Fin (2 ^ code.n)) (arity species))
    (rest : Space (Fin (2 ^ code.n)) ((addresses inventory).length - arity species))
    (extra : Fin (2 ^ (width - code.n * (addresses inventory).length)))
    (i : Fin (arity species)) (slot : Fin code.n) :
    finFunctionFinEquiv.symm (physical delivery layout ((resource, rest), extra))
        (wire delivery layout i slot) =
      finFunctionFinEquiv.symm (BlockRegister.blockAt resource i) slot := by
  change finFunctionFinEquiv.symm
    (InventoryBlockChart.physical width code.n place inventory layout
      (blocks delivery code.n (resource, rest), extra)) _ = _
  rw [wire, InventoryBlockChart.block_bit, selected_block]

#verify_clean blockAt_coordinates
#verify_clean coordinates_cast
#verify_clean selected_block
#verify_clean wire_exact
#verify_clean selected_bit

end FormalRV.Compile.InventoryResourceBits
