import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordCollection
import Mathlib.Data.List.Perm.Basic

/-!
# Executed and packed saved-record orders of the third loop

This module relates the executed interleaved record order to the source's packed record order. `chronological`
is the executed order, and `chronological_perm` shows that it is a permutation of the packed order, with
`chronological_length`, `chronological_nodup` and `chronological_fit`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout

def chronological (trips steps width pitch origin rec : Nat) : List Nat :=
  (List.range trips).flatMap (fun u ↦
    (List.range steps).map (fun k ↦ rec + u * steps + k) ++
      (List.range width).map (fun b ↦ origin + u * pitch + (pitch - width) + b))

theorem wrap_blocks (trips steps rec : Nat) :
    (List.range trips).flatMap (fun u ↦
      (List.range steps).map (fun k ↦ rec + u * steps + k)) =
        (List.range (trips * steps)).map (rec + ·) := by
  induction trips with
  | zero => simp
  | succ trips ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.map_map, Function.comp_def, Nat.add_assoc]

theorem chronological_perm (trips steps width pitch origin rec : Nat) :
    (chronological trips steps width pitch origin rec).Perm
      (collection trips (trips * steps) width pitch origin rec) := by
  have hp := (List.flatMap_append_perm (List.range trips)
    (fun u ↦ (List.range steps).map (fun k ↦ rec + u * steps + k))
    (fun u ↦ (List.range width).map
      (fun b ↦ origin + u * pitch + (pitch - width) + b))).symm
  rw [wrap_blocks] at hp
  exact hp

theorem chronological_length (trips steps width pitch origin rec : Nat) (hw : 0 < width) :
    (chronological trips steps width pitch origin rec).length = trips * (steps + width) := by
  rw [(chronological_perm trips steps width pitch origin rec).length_eq,
    collection_length trips (trips * steps) width pitch origin rec hw, Nat.mul_add]

theorem chronological_nodup (trips steps width pitch origin rec dim : Nat)
    (h : Geometry trips (trips * steps) width pitch origin rec dim) :
    (chronological trips steps width pitch origin rec).Nodup :=
  (chronological_perm trips steps width pitch origin rec).nodup_iff.mpr
    (collection_nodup trips (trips * steps) width pitch origin rec dim h)

theorem chronological_fit (trips steps width pitch origin rec dim : Nat)
    (h : Geometry trips (trips * steps) width pitch origin rec dim) :
    ∀ w ∈ chronological trips steps width pitch origin rec, w < dim := by
  intro w hw
  exact collection_fit trips (trips * steps) width pitch origin rec dim h w
    ((chronological_perm trips steps width pitch origin rec).mem_iff.mp hw)

#verify_clean wrap_blocks
#verify_clean chronological_perm
#verify_clean chronological_length
#verify_clean chronological_nodup
#verify_clean chronological_fit

end FormalRV.Audit.Gidney2025.Loop3SavedRecordLayout
