import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout

/-!
# Inventory layout check from injective placement

This module derives the finite inventory layout check from bounded, injective virtual placement: `Valid`
states the placement conditions, `Valid.checked` gives the check and `Valid.extend` extends it to more
factors. Every physical coordinate of each code block is included, even outside logical support.
-/

namespace FormalRV.Compile.VirtualLayout

open AddressedPauliMatrix TranslationValidation

structure Valid (width n : Nat) (place : Placement) (inventory : List GroundFactor) : Prop where
  bounded : ∀ a ∈ addresses inventory, ∀ i < n, place a i < width
  injective : ∀ a ∈ addresses inventory, ∀ b ∈ addresses inventory,
    ∀ i < n, ∀ j < n, place a i = place b j → a = b ∧ i = j

theorem Valid.checked (valid : Valid width n place inventory) :
    layoutValid width n place inventory = true := by
  rw [layoutValid, InventoryPhysicalLayout.placedWires_product]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true]
  constructor
  · apply (List.nodup_map_iff_inj_on
      ((addresses_distinct inventory).product List.nodup_range)).mpr
    intro a ha b hb equal
    obtain ⟨haa, hai⟩ := List.mem_product.mp ha
    obtain ⟨hba, hbi⟩ := List.mem_product.mp hb
    obtain ⟨sameA, sameI⟩ := valid.injective a.1 haa b.1 hba a.2 (List.mem_range.mp hai)
      b.2 (List.mem_range.mp hbi) equal
    exact Prod.ext sameA sameI
  · intro a ha
    obtain ⟨haa, hai⟩ := List.mem_product.mp ha
    exact decide_eq_true (valid.bounded a.1 haa a.2 (List.mem_range.mp hai))

theorem Valid.extend (valid : Valid width n place inventory) (factors : List GroundFactor)
    (members : ∀ a ∈ addresses factors, a ∈ addresses inventory) :
    Valid width n place (inventory ++ factors) := by
  have included (a : Address) (ha : a ∈ addresses (inventory ++ factors)) :
      a ∈ addresses inventory := by
    have either : a ∈ addresses inventory ∨ a ∈ addresses factors := by
      simpa [addresses, List.mem_eraseDups, List.mem_append] using! ha
    exact either.elim id (members a)
  exact ⟨fun a ha ↦ valid.bounded a (included a ha),
    fun a ha b hb ↦ valid.injective a (included a ha) b (included b hb)⟩

#verify_clean Valid.checked
#verify_clean Valid.extend

end FormalRV.Compile.VirtualLayout
