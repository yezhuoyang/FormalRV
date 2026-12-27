import FormalRV.Compile.Target.SparseReplayRefinement

/-!
# Allocation ceilings from canonical sparse replay

This module derives allocation ceilings from canonical sparse replay and its output bounds
(`atom_monotone`, `atom_end_ceiling`, `atoms_backward`, `Derivation.backward_bound`,
`Derivation.ceiling_bound`). Skipped guards reserve their decoded ceiling; no selected-branch
allocation summary is assumed.
-/

namespace FormalRV.Compile.SparseReplay

open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (Matched)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom_monotone (matched : PreparationMatch.Atom code decls before source target after) :
    before.ports.next ≤ after.ports.next := by
  cases matched with
  | ordinary h => exact le_rfl
  | preparation h => exact Nat.le_add_right _ _

theorem atom_end_ceiling (matched : PreparationMatch.Atom code decls before source target after) :
    ceiling (.atom target) ≤ after.ports.next := by
  cases matched with
  | ordinary h => cases h <;> exact Nat.zero_le _
  | preparation h => exact le_rfl

theorem atoms_backward (matched : List.Forall₂ (Matched code decls source target) before after)
    (bounded : ∀ c ∈ after, c.reserved ≤ limit) : ∀ c ∈ before, c.reserved ≤ limit := by
  induction matched with
  | nil => simp
  | @cons before after rest outputs head tail ih =>
      intro c member
      rcases List.mem_cons.mp member with rfl | member
      · exact (atom_monotone head).trans (bounded after (by simp))
      · exact ih (fun c hc ↦ bounded c (by simp [hc])) c member

theorem Derivation.backward_bound (d : Derivation code decls before source target after)
    (bounded : ∀ c ∈ after, c.reserved ≤ limit) : ∀ c ∈ before, c.reserved ≤ limit := by
  induction d with
  | skip => exact bounded
  | leaf matched =>
      intro c member
      exact (advance_monotone _ c).trans
        (atoms_backward matched bounded _ (List.mem_map.mpr ⟨c, member, rfl⟩))
  | seq first second firstIH secondIH => exact firstIH (secondIH bounded)
  | guard inside selector ih =>
      intro c member
      exact (advance_monotone _ c).trans
        (bounded _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, member, rfl⟩)))

theorem Derivation.ceiling_bound (d : Derivation code decls before source target after)
    (nonempty : before ≠ []) (bounded : ∀ c ∈ after, c.reserved ≤ limit) :
    top target ≤ limit := by
  induction d with
  | skip => exact Nat.zero_le _
  | @leaf source target after before matched =>
      cases before with
      | nil => exact False.elim (nonempty rfl)
      | cons input rest =>
          cases matched with
          | cons head tail =>
              simpa only [top, Nat.max_zero] using!
                (atom_end_ceiling head).trans (bounded _ (by simp))
  | seq first second firstIH secondIH =>
      rw [top_append]
      exact max_le (firstIH nonempty (second.backward_bound bounded))
        (secondIH (first.nonempty nonempty) bounded)
  | @guard before taken ctx site body target pair inside selector ih =>
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil before nonempty
      have bound := (guard_ceiling target input).trans
        (bounded _ (List.mem_append_right _ (List.mem_map.mpr ⟨input, member, rfl⟩)))
      simpa only [top, ceiling, Nat.max_zero] using! bound

#verify_clean atom_monotone
#verify_clean atom_end_ceiling
#verify_clean atoms_backward
#verify_clean Derivation.backward_bound
#verify_clean Derivation.ceiling_bound

end FormalRV.Compile.SparseReplay
