import FormalRV.Compile.Lowering.Scoped.ScopedCursorContext

/-!
# Classical cursor history of an accepted scoped sequence

The accepted sequence constructs the complete classical cursor history: `Lowered.execute` runs it,
and `Lowered.execute_records`, `Lowered.context` and `Lowered.contexts` give the resulting records
and contexts. No intermediate active-port, record or reservation invariant is supplied to the
induction.
-/

namespace FormalRV.Compile.ScopedSequenceRecords

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedCursorContext (Invariant update)

def Lowered.execute (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (cursor : Cursor) : Cursor :=
  match d with
  | .nop _ | .conditional _ | .familyConditional _ _ => cursor
  | .leaf result _ => update result offset above env cursor
  | .seq a b => b.execute offset above env (a.execute offset above env cursor)

theorem Lowered.execute_records (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) (cursor : Cursor) :
    (d.execute offset above env cursor).records =
      d.executeRecords offset above env cursor.records := by
  induction d generalizing cursor with
  | nop | conditional | familyConditional => rfl
  | leaf result plain => exact ScopedCursorContext.update_records result offset above env cursor
  | seq a b ia ib => exact (ib _).trans (congrArg (b.executeRecords offset above env) (ia cursor))

theorem Lowered.context (d : Lowered cfg depth before source output)
    (valid : Invariant cfg offset above env ctx before cursor)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Invariant cfg offset above env ctx output.after (d.execute offset above env cursor) := by
  induction d generalizing cursor with
  | nop | conditional | familyConditional => exact valid
  | leaf result plain => exact ScopedCursorContext.leaf result valid depth fresh rounds
  | seq a b ia ib => exact ib (ia valid)

theorem Lowered.contexts (d : Lowered cfg depth before source output)
    (cursors : List Cursor) (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    ∀ c ∈ cursors.map (d.execute offset above env),
      Invariant cfg offset above env ctx output.after c := by
  intro c member
  obtain ⟨initial, originMember, rfl⟩ := List.mem_map.mp member
  exact d.context (valid initial originMember) fresh rounds

#verify_clean Lowered.execute_records
#verify_clean Lowered.context
#verify_clean Lowered.contexts

end FormalRV.Compile.ScopedSequenceRecords
