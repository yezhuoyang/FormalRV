import FormalRV.Compile.Lowering.Scoped.ScopedScalarHistory
import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopHistories
import FormalRV.Compile.Lowering.Loops.LoopRecordFamilyHistory

/-!
# Escaping loop record family of the common body

This module shows that the accepted common body supplies its escaping loop record `family`: exact scoped
branch histories reconstruct every predecessor path (`Relates`, `path`, `row`, `ledger`), and `returned`
proves that the family retains iteration-before-site order and exports no fictional writes on skipped branches
or zero-trip loops.
-/

namespace FormalRV.Compile.ScopedLoopRecordReturn

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)
open ScopedScalarHistory (rows placed)

def family (binder : String) (lo hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (above depth : Nat) (before after : State) : RecordFamilies.Family :=
  ⟨binder, lo, hi, .lit 0, .lit 0, placed offset.record above depth (rows before after)⟩

def Relates (env : Environment) (entries : List SymbolicRecordLookup.Entry)
    (input output : Cursor) (history : ContextHistory.History) : Prop :=
  history.records.map Prod.fst = entries ∧
    (∀ item ∈ history.records, item.1.certain = true → item.2 = true) ∧
    output.records = RecordLedger.apply (SymbolicRecordLookup.history env history.records)
      input.records

theorem path (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (envs : Nat → Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ScopedRecordHistory.Branches (envs i) offset.record above
      before.records.exports output.after.records.exports (cursors i) (cursors (i + 1)))
    (final : Cursor) (member : final ∈ cursors count) :
    ∃ nodes : Nat → Cursor, ∃ histories : Nat → ContextHistory.History,
      nodes 0 ∈ cursors 0 ∧ nodes count = final ∧
      ∀ i < count, Relates (envs i) (placed offset.record above depth (rows before output.after))
        (nodes i) (nodes (i + 1)) (histories i) := by
  induction count generalizing final with
  | zero => exact ⟨fun _ ↦ final, fun _ ↦ {}, member, rfl, by intros; omega⟩
  | succ count ih =>
      obtain ⟨previous, present, delta⟩ := steps count (by omega) final member
      obtain ⟨records, shape, known, ledger⟩ :=
        ScopedScalarHistory.delta delta (rows before output.after) (ScopedScalarHistory.generated d)
      let history : ContextHistory.History := ⟨[], records⟩
      have related : Relates (envs count)
          (placed offset.record above depth (rows before output.after)) previous final history :=
        ⟨shape, known, ledger⟩
      obtain ⟨nodes, histories, initial, last, earlier⟩ :=
        ih (fun i hi ↦ steps i (by omega)) previous present
      refine ⟨Function.update nodes (count + 1) final,
        Function.update histories count history, ?_, by simp, ?_⟩
      · simpa using initial
      · intro i hi
        by_cases finalStep : i = count
        · subst i
          simpa [last] using related
        · have hn : i ≠ count + 1 := by omega
          have hs : i + 1 ≠ count + 1 := by omega
          simpa only [Function.update_of_ne finalStep, Function.update_of_ne hn,
            Function.update_of_ne hs] using earlier i (by omega)

theorem row (env : Environment) (binder : String) (lo hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (before after : State)
    (i : Nat) (history : ContextHistory.History) :
    LoopRecordHistory.row env (family binder lo hi offset above depth before after) i history =
      SymbolicRecordLookup.history
        (ScopedLoopIterations.environment env binder (env.eval lo) i) history.records := by
  have shifted : RecordLedger.shifted 0 = id := by
    funext write
    simp [RecordLedger.shifted]
  simp only [LoopRecordHistory.row, LoopRecordHistory.slot, family, Environment.eval,
    nexpr_eval, Nat.mul_zero, Nat.add_zero, shifted, List.map_id]
  rfl

theorem ledger (env : Environment) (binder : String) (lo hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (before after : State)
    (nodes : Nat → Cursor) (histories : Nat → ContextHistory.History) (count : Nat)
    (steps : ∀ i < count, Relates (ScopedLoopIterations.environment env binder (env.eval lo) i)
      (placed offset.record above depth (rows before after))
      (nodes i) (nodes (i + 1)) (histories i)) :
    (nodes count).records = LoopRecordHistory.execute env
      (family binder lo hi offset above depth before after) histories count (nodes 0).records := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [(steps count (by omega)).2.2, LoopRecordHistory.execute, row,
        ih (fun i hi ↦ steps i (by omega))]

theorem returned (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (binder : String) (lo hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above : Nat) (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi - env.eval lo,
      ScopedRecordHistory.Branches (ScopedLoopIterations.environment env binder (env.eval lo) i)
        offset.record above before.records.exports output.after.records.exports
        (cursors i) (cursors (i + 1)))
    (imports : List RecordFamilies.Export)
    (initial : ∀ c ∈ cursors 0, RecordFamilies.Tracks env imports c.records) :
    ∀ final ∈ cursors (env.eval hi - env.eval lo), RecordFamilies.Tracks env
      (.loop (family binder lo hi offset above depth before output.after) :: imports)
      final.records := by
  intro final member
  obtain ⟨nodes, histories, input, last, runs⟩ := path d
    (ScopedLoopIterations.environment env binder (env.eval lo)) offset above cursors
    (env.eval hi - env.eval lo) steps final member
  have tracked := LoopRecordHistory.sequential_tracked env
    (family binder lo hi offset above depth before output.after) histories
    (fun i hi ↦ (runs i hi).1.symm) (fun i hi ↦ (runs i hi).2.1) (initial (nodes 0) input)
  change RecordFamilies.Tracks env (.loop (family binder lo hi offset above depth before
    output.after) :: imports) (LoopRecordHistory.execute env
      (family binder lo hi offset above depth before output.after) histories
      (env.eval hi - env.eval lo) (nodes 0).records) at tracked
  rw [← ledger env binder lo hi offset above depth before output.after nodes histories _ runs,
    last] at tracked
  exact tracked

#verify_clean path
#verify_clean row
#verify_clean ledger
#verify_clean returned

end FormalRV.Compile.ScopedLoopRecordReturn
