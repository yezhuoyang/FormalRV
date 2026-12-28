import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.Loop3SavedRecordSource

/-!
# Relative saved-record positions of the third loop

Relative record positions do not underflow when the classical origin precedes `cb`. `relativeWire`
is the position relative to the origin, `cb_le_packedWire` and `relativeWire_correct` prove the
bound and its meaning, and `relative_selection_properties` collects the properties of the relative
selection.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop3SavedRecordSource

open HoareLoop3Layout (Layout localEnd)
open Loop3SavedRecordLayout (wire)

def relativeWire (origin : Nat) (v : String → Nat) (k : Nat) : Nat :=
  packedWire v k - origin

theorem cb_le_packedWire (v : String → Nat) (h : Layout v) (k : Nat) :
    v "cb" ≤ packedWire v k := by
  have hb := h.local_before_persistent
  unfold localEnd at hb
  unfold packedWire wire
  split_ifs <;> omega

theorem relativeWire_correct (origin : Nat) (v : String → Nat) (h : Layout v)
    (ho : origin ≤ v "cb") (k : Nat) :
    origin + relativeWire origin v k = packedWire v k := by
  have hb := cb_le_packedWire v h k
  unfold relativeWire
  omega

theorem relative_selection (origin : Nat) (v : String → Nat) (h : Layout v)
    (ho : origin ≤ v "cb") :
    (List.range (count v)).map (fun k ↦ origin + relativeWire origin v k) = selected v := by
  rw [← selected_eq]
  apply List.map_congr_left
  intro k _
  exact relativeWire_correct origin v h ho k

theorem relative_selection_properties (origin : Nat) (v : String → Nat) (h : Layout v)
    (ho : origin ≤ v "cb") :
    let ws := (List.range (count v)).map (fun k ↦ origin + relativeWire origin v k)
    ws.length = count v ∧ ws.Nodup ∧ ∀ w ∈ ws, w < v "dim" := by
  dsimp only
  rw [relative_selection origin v h ho]
  exact selected_properties v h

#verify_clean cb_le_packedWire
#verify_clean relativeWire_correct
#verify_clean relative_selection
#verify_clean relative_selection_properties

end FormalRV.Audit.Gidney2025.Loop3SavedRecordSource
