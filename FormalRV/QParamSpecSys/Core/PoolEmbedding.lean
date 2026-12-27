import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import FormalRV.Verifier.ProofGate

/-!
# Finite homogeneous-pool placement

This module proves finite homogeneous-pool placement lemmas: `placement_exists`, `placement_card_le` and
`extend_placement`. A change of the live-key set can preserve the slot of every retained key; only newly
live keys need assignments from the unused complement. These are finite-set lemmas, not a second
ownership ledger or a geometric routing model.
-/

namespace FormalRV.QParamSpecSys.PoolEmbedding

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- The cardinality bound suffices to place one finite live-key set in the pool. -/
theorem placement_exists (keys : Finset α) (capacity : Nat) (bound : keys.card ≤ capacity) :
    Nonempty (keys ↪ Fin capacity) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using! bound

omit [DecidableEq α] in
/-- Distinct live keys cannot share slots, so every placement implies the cardinality bound. -/
theorem placement_card_le (keys : Finset α) (capacity : Nat)
    (placement : keys ↪ Fin capacity) : keys.card ≤ capacity := by
  simpa using! Fintype.card_le_of_embedding placement

/-- New live keys receive free slots while every retained key keeps its incoming slot.
The claim includes empty pools and arbitrary incoming placements; no relocation is assumed. -/
theorem extend_placement (oldKeys newKeys : Finset α) (capacity : Nat)
    (incoming : oldKeys ↪ Fin capacity) (bound : newKeys.card ≤ capacity) :
    ∃ next : newKeys ↪ Fin capacity,
      ∀ key (old : key ∈ oldKeys) (live : key ∈ newKeys),
        next ⟨key, live⟩ = incoming ⟨key, old⟩ := by
  let retained : (oldKeys ∩ newKeys : Finset α) ↪ Fin capacity :=
    ⟨fun key ↦ incoming ⟨key.val, (Finset.mem_inter.mp key.property).1⟩,
      fun a b same ↦ Subtype.ext
        (congrArg (fun key : oldKeys ↦ (key : α)) (incoming.injective same))⟩
  let occupied : Finset (Fin capacity) := Finset.univ.map retained
  let free : Finset (Fin capacity) := Finset.univ \ occupied
  have occupied_card : occupied.card = (oldKeys ∩ newKeys).card := by
    simp [occupied]
  have free_card : free.card = capacity - (oldKeys ∩ newKeys).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ occupied), occupied_card]
    simp
  have fresh_card : Fintype.card (newKeys \ oldKeys : Finset α) ≤ free.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, free_card]
    omega
  obtain ⟨fresh, fresh_range⟩ := Function.Embedding.exists_of_card_le_finset fresh_card
  have retained_occupied (key : α) (old : key ∈ oldKeys) (live : key ∈ newKeys) :
      incoming ⟨key, old⟩ ∈ occupied := by
    exact Finset.mem_map.mpr ⟨⟨key, Finset.mem_inter.mpr ⟨old, live⟩⟩,
      Finset.mem_univ _, rfl⟩
  have fresh_unoccupied (key : (newKeys \ oldKeys : Finset α)) :
      fresh key ∉ occupied :=
    (Finset.mem_sdiff.mp (fresh_range ⟨key, rfl⟩)).2
  let nextMap (key : newKeys) : Fin capacity :=
    if old : key.val ∈ oldKeys then incoming ⟨key.val, old⟩
    else fresh ⟨key.val, Finset.mem_sdiff.mpr ⟨key.property, old⟩⟩
  have injective : Function.Injective nextMap := by
    intro a b same
    by_cases ha : a.val ∈ oldKeys <;> by_cases hb : b.val ∈ oldKeys
    · have values : incoming ⟨a.val, ha⟩ = incoming ⟨b.val, hb⟩ := by
        simpa only [nextMap, dite_eq_left ha, dite_eq_left hb] using! same
      exact Subtype.ext
        (congrArg (fun key : oldKeys ↦ (key : α)) (incoming.injective values))
    · have values : incoming ⟨a.val, ha⟩ =
          fresh ⟨b.val, Finset.mem_sdiff.mpr ⟨b.property, hb⟩⟩ := by
        simpa only [nextMap, dite_eq_left ha, dite_eq_right hb] using! same
      exact False.elim (fresh_unoccupied _ (values ▸ retained_occupied a.val ha a.property))
    · have values : fresh ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩ =
          incoming ⟨b.val, hb⟩ := by
        simpa only [nextMap, dite_eq_right ha, dite_eq_left hb] using! same
      exact False.elim (fresh_unoccupied _ (values.symm ▸ retained_occupied b.val hb b.property))
    · have values : fresh ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩ =
          fresh ⟨b.val, Finset.mem_sdiff.mpr ⟨b.property, hb⟩⟩ := by
        simpa only [nextMap, dite_eq_right ha, dite_eq_right hb] using! same
      exact Subtype.ext (congrArg (fun key : (newKeys \ oldKeys : Finset α) ↦ (key : α))
        (fresh.injective values))
  refine ⟨⟨nextMap, injective⟩, ?_⟩
  intro key old live
  exact dite_eq_left old

#verify_clean placement_exists
#verify_clean placement_card_le
#verify_clean extend_placement

end FormalRV.QParamSpecSys.PoolEmbedding
