import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordCollection
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Layout

/-!
# Saved-record map geometry from the parsed third-loop guard

The parsed third-loop guard supplies the saved-record map's geometry. `count`, `selected` and
`packedWire` define the map, `wrap_wire` and `swap_wire` place its two kinds of record, and
`properties_of_requires` derives its properties from the parsed `requires`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop3SavedRecordSource

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareLoop3Layout (Layout firstSize roundSize stepSize localEnd stepBase slot)
open Loop3SavedRecordLayout
open ResourceProof (gDefs)
open HoareLoop3RecordGuard (loopRow)

def count (v : String → Nat) : Nat :=
  (v "W3a" - 2) * v "W3b" + (v "W3a" - 2) * (v "ell" + 1)

def selected (v : String → Nat) : List Nat :=
  collection (v "W3a" - 2) ((v "W3a" - 2) * v "W3b") (v "ell" + 1)
    (roundSize v) (v "cb" + firstSize v) (v "recBase")

def packedWire (v : String → Nat) : Nat → Nat :=
  wire ((v "W3a" - 2) * v "W3b") (v "ell" + 1)
    (roundSize v) (v "cb" + firstSize v) (v "recBase")

theorem geometry (v : String → Nat) (h : Layout v) :
    Geometry (v "W3a" - 2) ((v "W3a" - 2) * v "W3b") (v "ell" + 1)
      (roundSize v) (v "cb" + firstSize v) (v "recBase") (v "dim") := by
  refine ⟨by omega, by unfold roundSize; omega, ?_, ?_⟩
  · have hh := h.local_before_persistent
    unfold localEnd at hh
    omega
  · exact h.persistent_fit.trans h.records_fit

theorem selected_eq (v : String → Nat) :
    (List.range (count v)).map (packedWire v) = selected v :=
  mapped_wires_eq _ _ _ _ _ _ (by omega)

theorem wrap_wire (v : String → Nat) (u k : Nat)
    (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    packedWire v (u * v "W3b" + k) = slot v (u + 2) k := by
  have hm := Nat.mul_le_mul_right (v "W3b") (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at hm
  rw [packedWire, wire_of_wrap _ _ _ _ _ _ (by omega)]
  simp only [slot, Nat.add_sub_cancel, Nat.add_assoc]

theorem swap_wire (v : String → Nat) (u b : Nat) (hb : b < v "ell" + 1) :
    packedWire v ((v "W3a" - 2) * v "W3b" + u * (v "ell" + 1) + b) =
      stepBase v (u + 2) (v "W3b") + b := by
  rw [packedWire, wire_of_swap _ _ _ _ _ _ _ (by omega) hb]
  simp only [stepBase, Nat.add_sub_cancel]
  have hr : roundSize v - (v "ell" + 1) = v "W3b" * stepSize v := by
    unfold roundSize
    omega
  rw [hr]

theorem selected_properties (v : String → Nat) (h : Layout v) :
    (selected v).length = count v ∧ (selected v).Nodup ∧
      ∀ w ∈ selected v, w < v "dim" :=
  ⟨collection_length _ _ _ _ _ _ (by omega),
    collection_nodup _ _ _ _ _ _ _ (geometry v h),
    collection_fit _ _ _ _ _ _ _ (geometry v h)⟩

theorem properties_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c loopRow.requires) :
    (selected v).length = count v ∧ (selected v).Nodup ∧
      ∀ w ∈ selected v, w < v "dim" :=
  selected_properties v (HoareLoop3Layout.layout_of_requires F c v hv hr)

#verify_clean geometry
#verify_clean selected_eq
#verify_clean wrap_wire
#verify_clean swap_wire
#verify_clean selected_properties
#verify_clean properties_of_requires

end FormalRV.Audit.Gidney2025.Loop3SavedRecordSource
