import FormalRV.Compile.Lowering.Scoped.ScopedResourceWindows

/-!
# Resource floors and record freshness of the scoped cursor

This module defines the resource `Invariant` under which resource floors and record freshness advance with the
actual scoped cursor (`leaf`, `sequence`, `fresh`). Imported allocation reservations remain imports when new
local reservations are appended (`leaf_imports`, `imports`).
-/

namespace FormalRV.Compile.ScopedResourceContext

open TranslationValidation (Environment)
open ScopedResourceWindows (bases position)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)

structure Invariant (cfg : Config) (env : Environment) (offset : ProgramRelocation.Offsets)
    (state : ScopedSequenceRecords.State) (cursor : Cursor) : Prop where
  recordCeiling : ∀ pair ∈ cursor.records.used, pair.2 ≤ (bases env offset (position state)).record
  physicalFloor : ∀ pair ∈ env.usedAncilla, pair.2 ≤ (bases env offset (position state)).physical
  recordFloor : ∀ pair ∈ env.usedRecord, pair.2 ≤ (bases env offset (position state)).record
  syndromeFloor : ∀ pair ∈ env.usedSyndrome, pair.2 ≤ (bases env offset (position state)).syndrome
  names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla"

theorem leaf (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position source)
    (valid : Invariant cfg env offset before cursor) (above depth : Nat) :
    Invariant cfg env offset (ScopedSequenceRecords.returned depth before result).after
      (ScopedCursorContext.update result offset above env cursor) := by
  have growth :=
    (ScopedResourceWindows.step cfg env offset above (position before) result.op).ordered
  refine ⟨?_, fun pair member ↦ (valid.physicalFloor pair member).trans growth.1,
    fun pair member ↦ (valid.recordFloor pair member).trans growth.2.1,
    fun pair member ↦ (valid.syndromeFloor pair member).trans growth.2.2.1, valid.names⟩
  intro pair member
  cases shape : result.op with
  | measure target reg index =>
      simp only [ScopedCursorContext.update, shape, Cursor.write, ↓reduceIte] at member
      change pair ∈ _ :: cursor.records.used at member
      rcases List.mem_cons.mp member with rfl | member
      · simp [ScopedSequenceRecords.returned, bases, position, ScopedLeafEmission.Result.after,
          ScopedLeafEmission.next, shape, LocalLowering.next, ScopedRecursiveContext.entry,
          ExecutionMatch.finalPair, RelocatedSurgerySyntax.decoded,
          ValidationTraversal.CallFrame.protocol, ValidationTraversal.offsetBand,
          ProgramRelocation.protocol,
          ProgramRelocation.merged, ScopedLeafEmission.protocol, SurgeryEmission.emit,
          SurgeryEmission.span, ProgramRelocation.band, FormalRV.QParamQEC.Syntax.Band.at,
          Environment.eval, nexpr_eval]
      · exact (valid.recordCeiling pair member).trans growth.2.1
  | prepare species index | frame target | rotation spec | conditional band target =>
      simp only [ScopedCursorContext.update, shape, Cursor.prepare] at member
      exact (valid.recordCeiling pair member).trans growth.2.1

theorem sequence (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (valid : Invariant cfg env offset before cursor) (above : Nat) :
    Invariant cfg env offset output.after (d.execute offset above env cursor) := by
  induction d generalizing cursor with
  | nop | conditional | familyConditional => exact valid
  | leaf result plain => exact leaf result valid above depth
  | seq a b ia ib => exact ib (ia valid)

theorem leaf_imports (result : ScopedLeafEmission.Result cfg caller initial source)
    (imports : OriginAllocationLedger.Imports env above offset caller.ledger)
    (fresh : above < depth) :
    OriginAllocationLedger.Imports env above offset (result.bindings depth).ledger := by
  intro reservation member old
  change reservation ∈ _ :: caller.ledger at member
  rcases List.mem_cons.mp member with rfl | member
  · change depth ≤ above at old
    omega
  · exact imports reservation member old

theorem imports (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (initial : OriginAllocationLedger.Imports env above offset before.position.bindings.ledger)
    (fresh : above < depth) :
    OriginAllocationLedger.Imports env above offset output.after.position.bindings.ledger := by
  induction d with
  | nop | conditional | familyConditional => exact initial
  | leaf result plain => exact leaf_imports result initial fresh
  | seq a b ia ib => exact ib (ia initial)

theorem fresh (valid : Invariant cfg env offset before cursor)
    (above : Nat) (target : FormalRV.QParamQEC.Syntax.LTarget) (rounds : 0 < cfg.code.d) :
    ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded
      (ProgramRelocation.protocol offset above
        (ScopedLeafEmission.protocol cfg (position before) target))) ∉ cursor.records.used := by
  intro member
  have ceiling := valid.recordCeiling _ member
  rw [RelocatedSurgerySyntax.decoded, LocalLowering.framed_final_pair] at ceiling
  change env.eval offset.record + (env.eval before.position.position.record + 2 * cfg.code.d) ≤
    env.eval offset.record + env.eval before.position.position.record at ceiling
  omega

#verify_clean leaf
#verify_clean sequence
#verify_clean leaf_imports
#verify_clean imports
#verify_clean fresh

end FormalRV.Compile.ScopedResourceContext
