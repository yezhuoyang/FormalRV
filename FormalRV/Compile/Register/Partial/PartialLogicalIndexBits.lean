import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation
import FormalRV.Compile.Register.Inventory.InventoryBlockChart

/-!
# Bit laws of the partial source and storage charts

This module gives the exact selected and unselected bits of the partial source/storage charts:
`physical_bit` and `source_bit` read the selected bits, `bound` relates them for a bound port, and
`physical_unused` and `source_unbound` cover unused storage wires and unbound source slots (`cast_read`
handles width casts). The same active basis labels appear on both sides; changing them cannot alter an
unselected wire.
-/

namespace FormalRV.Compile.PartialLogicalIndexBits

open PartialLogicalLayout PartialLogicalReduction

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem cast_read {a b : Nat} (hab : a = b) (state : Fin (2 ^ a)) (slot : Fin b) :
    finFunctionFinEquiv.symm (finCongr (congrArg (2 ^ ·) hab) state) slot =
      finFunctionFinEquiv.symm state ((finCongr hab).symm slot) := by
  subst b
  rfl

theorem physical_bit (c : Certificate ports)
    (h : Fin (2 ^ (storageWidth - (support ports).length)))
    (a : Fin (2 ^ (support ports).length)) (i : Fin (support ports).length) :
    finFunctionFinEquiv.symm (index c (h, a)) (physical ports i) =
      finFunctionFinEquiv.symm a i := by
  unfold index
  rw [Equiv.trans_apply, cast_read (Nat.add_sub_of_le c.physical_capacity)]
  exact c.physicalLayout.bit h a i

theorem source_bit
    (h : Fin (2 ^ (sourceWidth - (support ports).length)))
    (a : Fin (2 ^ (support ports).length)) (i : Fin (support ports).length) :
    finFunctionFinEquiv.symm (PartialLogicalObservation.sourceIndex ports (h, a))
        (source ports i) = finFunctionFinEquiv.symm a i := by
  unfold PartialLogicalObservation.sourceIndex
  rw [Equiv.trans_apply, cast_read (Nat.add_sub_of_le (source_capacity ports))]
  exact (sourceLayout ports).bit h a i

theorem bound (c : Certificate ports)
    (hs : Fin (2 ^ (sourceWidth - (support ports).length)))
    (hp : Fin (2 ^ (storageWidth - (support ports).length)))
    (a : Fin (2 ^ (support ports).length)) (i : Fin sourceWidth) (slot : Fin storageWidth)
    (hi : ports i = some slot) :
    finFunctionFinEquiv.symm (PartialLogicalObservation.sourceIndex ports (hs, a)) i =
      finFunctionFinEquiv.symm (index c (hp, a)) slot := by
  have hm : i ∈ support ports := (mem_support ports i).mpr (by simp [hi])
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
  have he : source ports j = i := hj
  have hslot : physical ports j = slot :=
    Option.some.inj ((physical_exact ports j).symm.trans (he ▸ hi))
  rw [← he, ← hslot, source_bit, physical_bit]

theorem physical_unused (c : Certificate ports) (slot : Fin storageWidth)
    (unused : ∀ i, ports i ≠ some slot)
    (h : Fin (2 ^ (storageWidth - (support ports).length)))
    (a b : Fin (2 ^ (support ports).length)) :
    finFunctionFinEquiv.symm (index c (h, a)) slot =
      finFunctionFinEquiv.symm (index c (h, b)) slot := by
  simp only [index, Equiv.trans_apply, cast_read (Nat.add_sub_of_le c.physical_capacity)]
  apply LogicalSubsystemObservation.inactive_bit
  intro i he
  have hs : physical ports i = slot :=
    (finCongr (Nat.add_sub_of_le c.physical_capacity)).symm.injective he
  exact unused (source ports i) (hs ▸ physical_exact ports i)

theorem source_unbound (i : Fin sourceWidth) (unbound : ports i = none)
    (h : Fin (2 ^ (sourceWidth - (support ports).length)))
    (a b : Fin (2 ^ (support ports).length)) :
    finFunctionFinEquiv.symm (PartialLogicalObservation.sourceIndex ports (h, a)) i =
      finFunctionFinEquiv.symm (PartialLogicalObservation.sourceIndex ports (h, b)) i := by
  simp only [PartialLogicalObservation.sourceIndex, Equiv.trans_apply,
    cast_read (Nat.add_sub_of_le (source_capacity ports))]
  apply LogicalSubsystemObservation.inactive_bit
  intro j he
  have hs : source ports j = i :=
    (finCongr (Nat.add_sub_of_le (source_capacity ports))).symm.injective he
  have hm : source ports j ∈ support ports := List.getElem_mem j.isLt
  rw [hs, mem_support, unbound] at hm
  contradiction

#verify_clean cast_read
#verify_clean physical_bit
#verify_clean source_bit
#verify_clean bound
#verify_clean physical_unused
#verify_clean source_unbound

end FormalRV.Compile.PartialLogicalIndexBits
