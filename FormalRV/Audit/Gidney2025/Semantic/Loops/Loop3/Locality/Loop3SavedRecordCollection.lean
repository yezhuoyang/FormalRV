import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordLayout

/-!
# Saved-record collection of the third loop

The packed record map is exactly the ordered collection of live record bands. `collection` is that ordered
collection; `mapped_wires_eq`, `collection_length`, `collection_nodup` and `collection_fit` give its wires,
length, distinctness and bounds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout

def collection (trips wrap width pitch origin rec : Nat) : List Nat :=
  (List.range wrap).map (rec + ·) ++ (List.range trips).flatMap (fun u ↦
    (List.range width).map (fun b ↦ origin + u * pitch + (pitch - width) + b))

theorem mapped_wires_eq (trips wrap width pitch origin rec : Nat) (hw : 0 < width) :
    (List.range (wrap + trips * width)).map (wire wrap width pitch origin rec) =
      collection trips wrap width pitch origin rec := by
  unfold collection
  induction trips with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, List.range_zero, List.flatMap_nil, List.append_nil]
    apply List.map_congr_left
    intro k hk
    exact wire_of_wrap wrap width pitch origin rec k (List.mem_range.mp hk)
  | succ trips ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, List.range_add, List.map_append, ih,
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    apply congrArg (List.append _)
    apply congrArg (List.append _)
    simp only [List.map_map]
    apply List.map_congr_left
    intro b hb
    exact wire_of_swap wrap width pitch origin rec trips b hw (List.mem_range.mp hb)

theorem collection_length (trips wrap width pitch origin rec : Nat) (hw : 0 < width) :
    (collection trips wrap width pitch origin rec).length = wrap + trips * width := by
  rw [← mapped_wires_eq trips wrap width pitch origin rec hw]
  simp

theorem collection_nodup (trips wrap width pitch origin rec dim : Nat)
    (h : Geometry trips wrap width pitch origin rec dim) :
    (collection trips wrap width pitch origin rec).Nodup := by
  rw [← mapped_wires_eq trips wrap width pitch origin rec h.width_pos]
  exact wires_nodup trips wrap width pitch origin rec dim h

theorem collection_fit (trips wrap width pitch origin rec dim : Nat)
    (h : Geometry trips wrap width pitch origin rec dim) :
    ∀ w ∈ collection trips wrap width pitch origin rec, w < dim := by
  rw [← mapped_wires_eq trips wrap width pitch origin rec h.width_pos]
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  exact wire_fit trips wrap width pitch origin rec dim k h (List.mem_range.mp hk)

#verify_clean mapped_wires_eq
#verify_clean collection_length
#verify_clean collection_nodup
#verify_clean collection_fit

end FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout
