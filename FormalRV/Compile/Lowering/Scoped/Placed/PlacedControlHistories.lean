import FormalRV.Compile.Lowering.Scoped.Placed.PlacedControlReplay
import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordHistoryChoices
import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortHistoryChoices

/-!
# Exact histories for placed control lowering

Sparse refinement changes reservation counters without changing active maps or record stores. This module
proves `correct_histories`: accepted control lowering (`ScopedControlLowering.Lowered`) supplies both the
exact record history and the exact active-port history for every canonical exit.
-/

namespace FormalRV.Compile.PlacedControlHistories

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant staticCursor boundary resources_static contexts resources)

theorem correct_histories (d : ScopedControlLowering.Lowered cfg depth before source output)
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
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors after ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports cursors after := by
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
    exact resources_static (floors original originalMember)
  let receipt := PlacedControlReplay.replay d shadow shadowValid shadowFloors ready fresh data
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
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp member
    rfl
  obtain ⟨after, replay, relations⟩ := SparseReplay.refine_dense receipt.plan.derivation
    occupied (boundary env offset before) reserved related
  refine ⟨after, replay, contexts relations (d.contexts shadow shadowValid fresh rounds),
    resources relations (d.resources shadow shadowFloors above), ?_, ?_⟩
  · apply ScopedRecordHistory.Branches.below relations
    intro c member
    obtain ⟨initial, initialMember, history⟩ :=
      ScopedRecordHistory.control d offset above env shadow fresh rounds c member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp initialMember
    exact ⟨original, originalMember, history⟩
  · apply ScopedPortHistory.Branches.below relations
    intro c member
    obtain ⟨initial, initialMember, history⟩ :=
      ScopedPortHistory.control d shadow shadowValid fresh rounds c member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp initialMember
    exact ⟨original, originalMember, history⟩

#verify_clean correct_histories

end FormalRV.Compile.PlacedControlHistories
