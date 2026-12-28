import FormalRV.Compile.Lowering.Scoped.Placed.PlacedSequenceReplay
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Sparse replay for placed sequence continuations

This module proves independent sparse replay for placed sequence continuations (`correct`, packaged
as `certifies`). Unused allocation slots are retained in the static cursor, while canonical producer
refinement determines the actual branch cursor. Readiness, contexts, resource floors and emitted
decoding are conclusions.
-/

namespace FormalRV.Compile.PlacedSparseReplay

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant staticCursor boundary)
open ScopedSequenceRecords (Lowered)

theorem correct (d : Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      PlacedAllocation.Ready env offset.logical above output.after.position.bindings ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      ∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c := by
  let shadow := cursors.map (staticCursor env offset before)
  have shadowValid : ∀ c ∈ shadow,
      ScopedCursorContext.Invariant cfg offset above env ctx before c := by
    intro c member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact (valid original originalMember).exact
  have shadowFloors : ∀ c ∈ shadow,
      ScopedResourceContext.Invariant cfg env offset before c := by
    intro c member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact ScopedSparseReplay.resources_static (floors original originalMember)
  let receipt := PlacedSequenceReplay.replay d shadow shadowValid shadowFloors ready fresh data
    positive rounds conditions (gadgets := gadgets) (fuel := fuel)
  have related : List.Forall₂ SparseReplay.Below cursors shadow := by
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c member
    exact ⟨(valid c member).bound, rfl⟩
  have occupied : shadow ≠ [] := by
    cases cursors with
    | nil => exact False.elim (nonempty rfl)
    | cons cursor rest => exact List.cons_ne_nil _ _
  have reserved : ∀ c ∈ shadow, c.reserved = boundary env offset before := by
    intro c member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rfl
  obtain ⟨after, replay, relations⟩ := SparseReplay.refine_dense receipt.plan.derivation
    occupied (boundary env offset before) reserved related
  refine ⟨after, replay, PlacedSequenceReplay.ready d ready fresh,
    ScopedSparseReplay.contexts relations (d.contexts shadow shadowValid fresh rounds), ?_⟩
  apply ScopedSparseReplay.resources relations
  intro c member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  exact ScopedResourceContext.sequence d (shadowFloors original originalMember) above

theorem certifies (d : Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls cursors
        (SourceExecution.expand gadgets fuel ctx source)
        (d.tree offset above env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.position.bindings ∧
      (∀ c ∈ certificate.after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      (∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env)
          (output.instructions.map (ProgramRelocation.program offset above)) =
            .ok (d.tree offset above env)) := by
  obtain ⟨after, replay, returned, contexts, resources⟩ := correct d cursors nonempty valid floors
    ready fresh data positive rounds conditions (gadgets := gadgets) (fuel := fuel)
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, returned, ending.symm ▸ contexts, ending.symm ▸ resources,
    fun targetGadgets budget targetFuel enough ↦
      d.sufficient offset above env targetGadgets budget targetFuel enough⟩

#verify_clean correct
#verify_clean certifies

end FormalRV.Compile.PlacedSparseReplay
