import FormalRV.Compile.Register.Partial.PartialLogicalSwap
import FormalRV.Compile.Register.Inventory.InventoryBlockChart

/-!
# Bit laws of the source/storage exchange chart

This module shows that the explicit exchange chart swaps only bound source/storage bits. It defines the
chart `index` and wire map `wire` and proves `bit`, `active_wire`, `hidden_wire`, `source_bit` and
`storage_bit`. These formulas expose the source holes and hidden storage needed in the zero-shadow
partial-trace calculation.
-/

namespace FormalRV.Compile.PartialLogicalSwapBits

open PartialLogicalLayout PartialLogicalSwap SystemTensorEmbedding SystemTensorPermutation

variable {sourceWidth storageWidth : Nat}
  (ports : Fin sourceWidth → Option (Fin storageWidth)) (c : Certificate ports)

def index : (Fin (2 ^ storageWidth) × Fin (2 ^ sourceWidth)) ≃
    Fin (2 ^ (storageWidth + sourceWidth)) :=
  (layout ports c).split.trans
    (finCongr (congrArg (2 ^ ·) (Nat.add_comm sourceWidth storageWidth)))

def wire (i : Fin (sourceWidth + storageWidth)) : Fin (storageWidth + sourceWidth) :=
  finCongr (Nat.add_comm sourceWidth storageWidth) (permutation ports c i)

theorem bit (h : Fin (2 ^ storageWidth)) (l : Fin (2 ^ sourceWidth))
    (i : Fin (sourceWidth + storageWidth)) :
    finFunctionFinEquiv.symm (index ports c (h, l)) (wire ports c i) =
      finFunctionFinEquiv.symm (paddingIndex sourceWidth storageWidth (l, h)) i := by
  unfold index wire
  rw [Equiv.trans_apply, InventoryBlockChart.cast_bit]
  exact basisPerm_bit (permutation ports c) _ i

theorem active_wire (i : Fin sourceWidth) :
    wire ports c (i.castAdd storageWidth) = PartialLogicalShadow.selection ports i := by
  unfold wire
  rw [placed]
  rfl

theorem hidden_wire (slot : Fin storageWidth) :
    wire ports c (slot.natAdd sourceWidth) =
      match reverse ports slot with
      | some i => i.natAdd storageWidth
      | none => slot.castAdd sourceWidth := by
  unfold wire
  rw [hidden_placed]
  rfl

theorem source_bit (h : Fin (2 ^ storageWidth)) (l : Fin (2 ^ sourceWidth))
    (i : Fin sourceWidth) :
    finFunctionFinEquiv.symm (index ports c (h, l)) (i.natAdd storageWidth) =
      match ports i with
      | some slot => finFunctionFinEquiv.symm h slot
      | none => finFunctionFinEquiv.symm l i := by
  cases hi : ports i with
  | none =>
    have hw := active_wire ports c i
    rw [PartialLogicalShadow.unbound ports i hi] at hw
    rw [← hw, bit, PartialLogicalShadow.padding_low]
  | some slot =>
    have hw := hidden_wire ports c slot
    rw [reverse_complete ports c i slot hi] at hw
    dsimp only at hw
    rw [← hw, bit, PartialLogicalShadow.padding_high]

theorem storage_bit (h : Fin (2 ^ storageWidth)) (l : Fin (2 ^ sourceWidth))
    (slot : Fin storageWidth) :
    finFunctionFinEquiv.symm (index ports c (h, l)) (slot.castAdd sourceWidth) =
      match reverse ports slot with
      | some i => finFunctionFinEquiv.symm l i
      | none => finFunctionFinEquiv.symm h slot := by
  cases hr : reverse ports slot with
  | none =>
    have hw := hidden_wire ports c slot
    rw [hr] at hw
    dsimp only at hw
    rw [← hw, bit, PartialLogicalShadow.padding_high]
  | some i =>
    have hw := active_wire ports c i
    rw [PartialLogicalShadow.bound ports i slot (reverse_sound ports slot i hr)] at hw
    rw [← hw, bit, PartialLogicalShadow.padding_low]

#verify_clean bit
#verify_clean active_wire
#verify_clean hidden_wire
#verify_clean source_bit
#verify_clean storage_bit

end FormalRV.Compile.PartialLogicalSwapBits
