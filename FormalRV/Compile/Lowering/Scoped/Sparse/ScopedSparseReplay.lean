import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlCorrect
import FormalRV.Compile.Target.SparseReplayBounds

/-!
# Scoped replay with unused allocation slots

This module defines scoped replay with unused allocation slots. The static cursor `staticCursor` retains the
compiler's reservation boundary (`boundary`); the actual cursor retains precisely the active ports and record
history, as the sparse `Invariant` states. The canonical sparse producer determines administrative advances
from emitted preparations. `correct` proves that accepted scoped lowering generates sparse replay, output
contexts and resource floors, `producer_after` that the independent producer returns the exact output cursors
of canonical replay, and `certifies` that one accepted lowering receipt constructs independent replay
acceptance.
-/

namespace FormalRV.Compile.ScopedSparseReplay

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)

def boundary (env : Environment) (offset : ProgramRelocation.Offsets) (state : State) : Nat :=
  env.eval offset.logical + env.eval state.position.bindings.next

def staticCursor (env : Environment) (offset : ProgramRelocation.Offsets) (state : State)
    (cursor : Cursor) : Cursor := { cursor with reserved := boundary env offset state }

structure Invariant (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) (ctx : Instrument.Context) (state : State)
    (cursor : Cursor) : Prop where
  bound : cursor.reserved ≤ boundary env offset state
  exact : ScopedCursorContext.Invariant cfg offset above env ctx state
    (staticCursor env offset state cursor)

theorem of_dense (valid : ScopedCursorContext.Invariant cfg offset above env ctx state shadow)
    (related : SparseReplay.Below actual shadow) :
    Invariant cfg offset above env ctx state actual := by
  have reserved : boundary env offset state = shadow.reserved := valid.reserved
  have same : staticCursor env offset state actual = shadow := by
    calc
      staticCursor env offset state actual =
          staticCursor env offset state { shadow with reserved := actual.reserved } :=
        congrArg (staticCursor env offset state) related.2
      _ = shadow := by simp only [staticCursor, reserved]
  exact ⟨by simpa only [reserved] using! related.1, same.symm ▸ valid⟩

theorem contexts (related : List.Forall₂ SparseReplay.Below actual shadow)
    (valid : ∀ c ∈ shadow, ScopedCursorContext.Invariant cfg offset above env ctx state c) :
    ∀ c ∈ actual, Invariant cfg offset above env ctx state c := by
  induction related with
  | nil => simp
  | @cons a b actual shadow relation relations ih =>
      intro c member
      rcases List.mem_cons.mp member with rfl | member
      · exact of_dense (valid b (by simp)) relation
      · exact ih (fun c member ↦ valid c (by simp [member])) c member

theorem resources_static (valid : ScopedResourceContext.Invariant cfg env offset state cursor) :
    ScopedResourceContext.Invariant cfg env offset state (staticCursor env offset state cursor) :=
  ⟨valid.recordCeiling, valid.physicalFloor, valid.recordFloor, valid.syndromeFloor, valid.names⟩

theorem resources_below (valid : ScopedResourceContext.Invariant cfg env offset state shadow)
    (related : SparseReplay.Below actual shadow) :
    ScopedResourceContext.Invariant cfg env offset state actual := by
  refine ⟨?_, valid.physicalFloor, valid.recordFloor, valid.syndromeFloor, valid.names⟩
  intro pair member
  rw [related.records] at member
  exact valid.recordCeiling pair member

theorem resources (related : List.Forall₂ SparseReplay.Below actual shadow)
    (valid : ∀ c ∈ shadow, ScopedResourceContext.Invariant cfg env offset state c) :
    ∀ c ∈ actual, ScopedResourceContext.Invariant cfg env offset state c := by
  induction related with
  | nil => simp
  | @cons a b actual shadow relation relations ih =>
      intro c member
      rcases List.mem_cons.mp member with rfl | member
      · exact resources_below (valid b (by simp)) relation
      · exact ih (fun c member ↦ valid c (by simp [member])) c member

/-- Accepted scoped lowering generates sparse replay, output contexts and resource floors.
No intermediate cursor histories or sparse replay witnesses are supplied. -/
theorem correct (d : ScopedControlLowering.Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) := by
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
  let receipt := d.replay shadow shadowValid shadowFloors allocated imports fresh data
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
  exact ⟨after, replay, contexts relations (d.contexts shadow shadowValid fresh rounds),
    resources relations (d.resources shadow shadowFloors above)⟩

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- The independent producer returns the exact output cursors derived by canonical replay. -/
theorem producer_after (d : SparseReplay.Derivation code decls cursors source
    (DynamicPreparationMatch.spine target) after) (nonempty : cursors ≠ []) :
    (SparseReplay.certifyAll code decls cursors source target).map
      SparseReplay.Certificate.after = some after := by
  have complete := d.complete nonempty []
  simp only [List.append_nil] at complete
  obtain ⟨receipt, accepted, equal⟩ := Option.map_eq_some_iff.mp complete
  have ending := congrArg (fun p ↦ p.1) equal
  have empty := congrArg (fun p ↦ p.2.2) equal
  dsimp only at ending empty
  simp [SparseReplay.certifyAll, accepted, empty, ending]

/-- A single accepted lowering receipt constructs independent replay acceptance, its output
invariants, and decoding of its relocated syntax at every sufficient budget and fuel. -/
theorem certifies (d : ScopedControlLowering.Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls cursors
        (SourceExecution.expand gadgets fuel ctx source) (d.tree offset above env) =
          some certificate ∧
      (∀ c ∈ certificate.after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      (∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env)
          (output.instructions.map (ProgramRelocation.program offset above)) =
            .ok (d.tree offset above env)) := by
  obtain ⟨after, replay, validAfter, floorsAfter⟩ := correct d cursors nonempty valid floors
    allocated imports fresh data positive rounds conditions (gadgets := gadgets) (fuel := fuel)
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (producer_after replay nonempty)
  exact ⟨certificate, accepted, ending.symm ▸ validAfter, ending.symm ▸ floorsAfter,
    fun targetGadgets budget targetFuel enough ↦
      d.expands offset above env targetGadgets budget targetFuel enough⟩

#verify_clean of_dense
#verify_clean contexts
#verify_clean resources_static
#verify_clean resources_below
#verify_clean resources
#verify_clean correct
#verify_clean producer_after
#verify_clean certifies

end FormalRV.Compile.ScopedSparseReplay
