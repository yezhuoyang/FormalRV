import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Register.VirtualLayout

/-!
# Virtual placement of one-qubit block families

This module gives a uniform virtual placement `place` for a family of one-physical-qubit blocks with
inventory `inventory`, and proves it valid (`member`, `layout`, `inventory_layout`,
`inventory_valid`, `extended_layout`). The layout is unbounded in the family size; no geometry or
finite inventory enumeration is assumed.
-/

namespace FormalRV.Compile.FlatAncillaLayout

open AddressedPauliMatrix TranslationValidation

def inventory (family : String) (width : Nat) : List GroundFactor :=
  (List.range width).map (fun i ↦ (family, i, 0, .z))

def place : Placement := fun a _ ↦ a.2

theorem member (family : String) (width : Nat) (a : Address) :
    a ∈ addresses (inventory family width) ↔ a.1 = family ∧ a.2 < width := by
  rcases a with ⟨name, slot⟩
  simp [addresses, inventory, address, List.mem_eraseDups, List.mem_map]
  aesop

theorem layout (family : String) (width : Nat) (fs : List GroundFactor)
    (members : ∀ a ∈ addresses fs, a.1 = family ∧ a.2 < width) :
    layoutValid width 1 place fs = true := by
  have wires : placedWires 1 place fs = (addresses fs).map Prod.snd := by
    simpa [placedWires, place] using! List.flatMap_pure_eq_map Prod.snd (addresses fs)
  simp only [layoutValid, wires, Bool.and_eq_true, decide_eq_true_eq, List.all_map,
    List.all_eq_true]
  constructor
  · apply (List.nodup_map_iff_inj_on (addresses_distinct fs)).mpr
    intro a ha b hb same
    exact Prod.ext ((members a ha).1.trans (members b hb).1.symm) same
  · intro a ha
    exact decide_eq_true (members a ha).2

theorem inventory_layout (family : String) (width : Nat) :
    layoutValid width 1 place (inventory family width) = true :=
  layout family width _ (fun a ha ↦ (member family width a).mp ha)

theorem inventory_valid (family : String) (width : Nat) :
    VirtualLayout.Valid width 1 place (inventory family width) := by
  constructor
  · intro a ha i hi
    exact ((member family width a).mp ha).2
  · intro a ha b hb i hi j hj equal
    have sameFamily := ((member family width a).mp ha).1.trans
      ((member family width b).mp hb).1.symm
    exact ⟨Prod.ext sameFamily equal, by omega⟩

theorem extended_layout (family : String) (width : Nat) (fs : List GroundFactor)
    (members : ∀ a ∈ addresses fs, a.1 = family ∧ a.2 < width) :
    layoutValid width 1 place (inventory family width ++ fs) = true := by
  apply layout family
  intro a ha
  have ha' : a ∈ addresses (inventory family width) ∨ a ∈ addresses fs := by
    simpa [addresses, List.mem_eraseDups, List.mem_append] using! ha
  rcases ha' with ha' | ha'
  · exact (member family width a).mp ha'
  · exact members a ha'

#verify_clean member
#verify_clean layout
#verify_clean inventory_layout
#verify_clean inventory_valid
#verify_clean extended_layout

end FormalRV.Compile.FlatAncillaLayout
