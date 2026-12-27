import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSummary
import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordHistoryChoices

/-!
# Sequential and loop histories for recursive record summaries

This module proves exact sequential and loop histories for recursive record summaries. The scoped adapter
`fromScoped` (built on `ofExports` and `ofHistory`) retains every exported family, including nested ones, and
fixes the incoming record store (`scoped_delta`). `Execution` states that a summary describes the change from
an input to an output store, with `Execution.seq`, `Execution.tracks` and `Execution.range`. The loop theorems
`path` and `range_return` follow an actual predecessor path through the supplied branch histories.
-/

namespace FormalRV.Compile.RecursiveRecordHistory

open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents iterations Tracks)
open ExecutionSimulation (Records)
open RecordLedger (Write)
open GuardedPreparationCursor (Cursor)
open EnvironmentTransport (bind)

def ofExports : List RecordFamilies.Export → Summary
  | [] => .empty
  | entry :: rest => .seq (ofExports rest) (.leaf entry)

def fromScoped (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (exports : List ScopedRecordOrigins.Export) : Summary :=
  ofExports (exports.map (fun entry ↦ (ScopedRecordOrigins.move offset above entry).entry))

theorem ofHistory (actual : List (RecordFamilies.Export × List Write))
    (valid : ∀ item ∈ actual, RecordFamilies.Represents env item.1 item.2) :
    Represents env (ofExports (actual.map Prod.fst)) (RecordFamilies.history actual) := by
  induction actual with
  | nil => exact .empty
  | cons item rest ih =>
      exact .seq (ih (fun x member ↦ valid x (List.mem_cons_of_mem _ member)))
        (.leaf (valid item List.mem_cons_self))

def Execution (env : Environment) (summary : Summary) (input output : Records) : Prop :=
  ∃ actual, Represents env summary actual ∧
    output.lookup = (RecordLedger.apply actual input).lookup

theorem scoped_delta (inside : ScopedRecordHistory.Delta env offset above before after input output)
    (shape : after = newer ++ before) :
    Execution env (fromScoped offset above newer) input output := by
  obtain ⟨actual, actualShape, valid, ledger⟩ := inside
  have tags : actual.map Prod.fst = newer :=
    List.append_cancel_right (actualShape.symm.trans shape)
  let placed := actual.map
    (fun item ↦ ((ScopedRecordOrigins.move offset above item.1).entry, item.2))
  have represented := ofHistory placed (by
    intro item member
    dsimp only [placed] at member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact valid original present)
  have summary : ofExports (placed.map Prod.fst) = fromScoped offset above newer := by
    simp only [placed, fromScoped, ← tags, List.map_map, Function.comp_def]
  refine ⟨ScopedRecordHistory.writes actual, ?_, ?_⟩
  · simpa only [summary, placed, RecordFamilies.history, ScopedRecordHistory.writes,
      List.flatMap_map, Function.comp_def] using! represented
  · rw [ledger]

theorem of_tracked (tracked : RecordFamilies.Tracks env entries records) :
    Tracks env (ofExports entries) records := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  exact ⟨RecordFamilies.history actual, initial, shape ▸ ofHistory actual valid, same⟩

theorem Execution.seq (first : Execution env a input middle)
    (second : Execution env b middle output) : Execution env (.seq a b) input output := by
  obtain ⟨left, leftValid, leftSame⟩ := first
  obtain ⟨right, rightValid, rightSame⟩ := second
  refine ⟨right ++ left, .seq leftValid rightValid, ?_⟩
  rw [RecordLedger.apply_append]
  exact rightSame.trans (RecordComposition.apply_lookup_congr _ _ _ leftSame)

theorem Execution.tracks (executed : Execution env summary input output)
    (tracked : Tracks env earlier input) : Tracks env (.seq earlier summary) output := by
  obtain ⟨actual, represented, same⟩ := executed
  obtain ⟨old, initial, oldValid, oldSame⟩ := tracked
  refine ⟨actual ++ old, initial, .seq oldValid represented, ?_⟩
  rw [RecordLedger.apply_append]
  exact same.trans (RecordComposition.apply_lookup_congr _ _ _ oldSame)

theorem iterations_succ (chunks : Nat → List Write) (count : Nat) :
    iterations chunks (count + 1) = chunks count ++ iterations chunks count := by
  simp [iterations, List.range_succ, List.reverse_append]

theorem Execution.range (env : Environment) (binder : String) (lo hi) (body : Summary)
    (states : Nat → Records)
    (steps : ∀ i < env.eval hi - env.eval lo,
      Execution (bind env binder (env.eval lo + i)) body (states i) (states (i + 1))) :
    Execution env (.range binder lo hi body) (states 0) (states (env.eval hi - env.eval lo)) := by
  classical
  let count := env.eval hi - env.eval lo
  let chunks := fun i ↦ if h : i < count then Classical.choose (steps i h) else []
  have valid (i : Nat) (inside : i < count) :
      Represents (bind env binder (env.eval lo + i)) body (chunks i) := by
    simpa only [chunks, dite_eq_left inside] using! (Classical.choose_spec (steps i inside)).1
  have transition (i : Nat) (inside : i < count) :
      (states (i + 1)).lookup = (RecordLedger.apply (chunks i) (states i)).lookup := by
    simpa only [chunks, dite_eq_left inside] using! (Classical.choose_spec (steps i inside)).2
  have accumulated (n : Nat) (within : n ≤ count) :
      (states n).lookup = (RecordLedger.apply (iterations chunks n) (states 0)).lookup := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [iterations_succ, RecordLedger.apply_append]
        exact (transition n (by omega)).trans
          (RecordComposition.apply_lookup_congr _ _ _ (ih (by omega)))
  exact ⟨iterations chunks count, .range chunks valid, accumulated count le_rfl⟩

theorem path (envs : Nat → Environment) (summaries : Nat → Summary)
    (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, ∀ output ∈ cursors (i + 1), ∃ input ∈ cursors i,
      Execution (envs i) (summaries i) input.records output.records)
    (final : Cursor) (member : final ∈ cursors count) :
    ∃ nodes : Nat → Cursor, nodes 0 ∈ cursors 0 ∧ nodes count = final ∧
      ∀ i < count, Execution (envs i) (summaries i) (nodes i).records (nodes (i + 1)).records := by
  induction count generalizing final with
  | zero => exact ⟨fun _ ↦ final, member, rfl, by intros; omega⟩
  | succ count ih =>
      obtain ⟨previous, present, step⟩ := steps count (by omega) final member
      obtain ⟨nodes, initial, last, earlier⟩ :=
        ih (fun i inside ↦ steps i (by omega)) previous present
      refine ⟨Function.update nodes (count + 1) final, by simpa using! initial, by simp, ?_⟩
      intro i inside
      by_cases finalStep : i = count
      · subst i
        simpa [last] using! step
      · have hn : i ≠ count + 1 := by omega
        have hs : i + 1 ≠ count + 1 := by omega
        simpa only [Function.update_of_ne hn, Function.update_of_ne hs]
          using! earlier i (by omega)

theorem range_return (env : Environment) (binder : String) (lo hi)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (before after newer : List ScopedRecordOrigins.Export) (shape : after = newer ++ before)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi - env.eval lo,
      ScopedRecordHistory.Branches (bind env binder (env.eval lo + i)) offset above before after
        (cursors i) (cursors (i + 1)))
    (initial : ∀ c ∈ cursors 0, Tracks env imports c.records) :
    ∀ final ∈ cursors (env.eval hi - env.eval lo), Tracks env
      (.seq imports (.range binder lo hi (fromScoped offset above newer))) final.records := by
  intro final member
  obtain ⟨nodes, input, last, transitions⟩ := path
    (fun i ↦ bind env binder (env.eval lo + i)) (fun _ ↦ fromScoped offset above newer) cursors
    (env.eval hi - env.eval lo) (by
      intro i inside output member
      obtain ⟨input, present, delta⟩ := steps i inside output member
      exact ⟨input, present, scoped_delta delta shape⟩) final member
  have executed := Execution.range env binder lo hi (fromScoped offset above newer)
    (fun i ↦ (nodes i).records) transitions
  dsimp only at executed
  rw [last] at executed
  exact executed.tracks (initial (nodes 0) input)

#verify_clean ofHistory
#verify_clean scoped_delta
#verify_clean of_tracked
#verify_clean Execution.seq
#verify_clean Execution.tracks
#verify_clean iterations_succ
#verify_clean Execution.range
#verify_clean path
#verify_clean range_return

end FormalRV.Compile.RecursiveRecordHistory
