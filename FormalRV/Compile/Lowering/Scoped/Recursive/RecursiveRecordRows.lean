import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordHistory
import FormalRV.Compile.Lowering.Loops.LoopRecordFamilyHistory

/-!
# Scalar rows of one iteration of a recursive record summary

This module recovers one iteration's scalar rows from recursive summary syntax: the inductive `Rows` relates a
summary to its rows and `produce` computes them. Optional execution weakens certainty but retains row order
and actual outcomes (`Rows.history`). A range over such rows has the existing exact family semantics
(`family`, `Rows.range`), which makes checked indexed-family selection reusable. No loop is expanded by the
row producer, and nested ranges are never silently flattened into rows.
-/

namespace FormalRV.Compile.RecursiveRecordRows

open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents iterations)
open SymbolicRecordLookup (Entry)
open FormalRV.QEC.Parametric (IdxExpr)

inductive Rows : Summary → List Entry → Type where
  | empty : Rows .empty []
  | scalar (entry : Entry) : Rows (.leaf (.scalar entry)) [entry]
  | seq (first : Rows a left) (second : Rows b right) : Rows (.seq a b) (right ++ left)
  | optional (body : Rows inside entries) :
      Rows (.optional inside) (entries.map GuardExports.record)
  | shift (body : Rows inside entries) :
      Rows (.shift base inside) (entries.map (CallReturn.record [] base))

def produce : (summary : Summary) → Option (Σ entries, Rows summary entries)
  | .empty => some ⟨[], .empty⟩
  | .leaf (.scalar entry) => some ⟨[entry], .scalar entry⟩
  | .seq a b => do
      let ⟨left, first⟩ ← produce a
      let ⟨right, second⟩ ← produce b
      return ⟨right ++ left, .seq first second⟩
  | .optional inside => do
      let ⟨entries, body⟩ ← produce inside
      return ⟨entries.map GuardExports.record, .optional body⟩
  | .shift base inside => do
      let ⟨entries, body⟩ ← produce inside
      return ⟨entries.map (CallReturn.record [] base), .shift body⟩
  | .barrier _ | .leaf (.loop _) | .range .. => none

theorem Rows.history (rows : Rows summary entries) (env : Environment)
    (actual : List RecordLedger.Write) (represented : Represents env summary actual) :
    ∃ chunks : List (Entry × Bool), chunks.map Prod.fst = entries ∧
      (∀ item ∈ chunks, item.1.certain = true → item.2 = true) ∧
      actual = SymbolicRecordLookup.history env chunks := by
  induction rows generalizing actual with
  | empty => cases represented; exact ⟨[], rfl, by simp, rfl⟩
  | scalar entry =>
      cases represented with
      | leaf valid =>
          obtain ⟨taken, known, shape⟩ := valid
          exact ⟨[(entry, taken 0 0)], rfl,
            (by intro item member; obtain rfl := List.mem_singleton.mp member; exact known),
            by simpa [SymbolicRecordLookup.history, RecordFamilies.writes] using! shape⟩
  | seq first second ia ib =>
      cases represented with
      | seq left right =>
          obtain ⟨a, aShape, aKnown, aWrites⟩ := ia _ left
          obtain ⟨b, bShape, bKnown, bWrites⟩ := ib _ right
          refine ⟨b ++ a, by simp [aShape, bShape], ?_, ?_⟩
          · intro item member
            rcases List.mem_append.mp member with member | member
            · exact bKnown item member
            · exact aKnown item member
          · simp [SymbolicRecordLookup.history, aWrites, bWrites]
  | @optional inside entries body ih =>
      cases represented with
      | taken valid =>
          obtain ⟨chunks, shape, _, writes⟩ := ih _ valid
          refine ⟨chunks.map (fun item ↦ (GuardExports.record item.1, item.2)), ?_, ?_, ?_⟩
          · simp [List.map_map, ← shape]
          · intro item member
            obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
            simp [GuardExports.record]
          · simpa only [SymbolicRecordLookup.history, List.flatMap_map, Function.comp_def]
              using! writes
      | skipped =>
          refine ⟨entries.map (fun entry ↦ (GuardExports.record entry, false)), ?_, ?_, ?_⟩
          · simp [List.map_map]
          · intro item member
            obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
            simp [GuardExports.record]
          · simp [SymbolicRecordLookup.history, SymbolicRecordLookup.writes]
  | @shift inside entries base body ih =>
      cases represented with
      | shift valid =>
          obtain ⟨chunks, shape, known, writes⟩ := ih _ valid
          refine ⟨chunks.map (CallReturn.recordChunk [] base), ?_, ?_, ?_⟩
          · simp [CallReturn.recordChunk, List.map_map, ← shape]
          · intro item member
            obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
            exact known entry present
          · rw [CallReturn.record_history, writes]
            rfl

def family (binder : String) (lo hi : IdxExpr) (entries : List Entry) : RecordFamilies.Family :=
  ⟨binder, lo, hi, .lit 0, .lit 0, entries⟩

theorem Rows.range (rows : Rows summary entries) (env : Environment)
    (represented : Represents env (.range binder lo hi summary) actual) :
    RecordFamilies.Represents env (.loop (family binder lo hi entries)) actual := by
  classical
  cases represented with
  | range chunks steps =>
      let result := family binder lo hi entries
      let histories : Nat → ContextHistory.History := fun i ↦
        if inside : i < env.eval hi - env.eval lo then
          ⟨[], Classical.choose (rows.history _ _ (steps i inside))⟩
        else {}
      have rowShape (i : Nat) (inside : i < env.eval hi - env.eval lo) :
          (histories i).records.map Prod.fst = entries ∧
          (∀ item ∈ (histories i).records, item.1.certain = true → item.2 = true) ∧
          chunks i = SymbolicRecordLookup.history
            (EnvironmentTransport.bind env binder (env.eval lo + i))
            (histories i).records := by
        simpa only [histories, dite_eq_left inside] using!
          Classical.choose_spec (rows.history _ _ (steps i inside))
      have exactRows : LoopRecordHistory.actual env result histories =
          iterations chunks (env.eval hi - env.eval lo) := by
        unfold LoopRecordHistory.actual iterations
        apply List.flatMap_congr
        intro i member
        have inside := List.mem_range.mp (List.mem_reverse.mp member)
        have shifted : RecordLedger.shifted 0 = id := by
          funext write
          simp [RecordLedger.shifted]
        simpa only [LoopRecordHistory.row, LoopRecordHistory.slot, result, family,
          Environment.eval, nexpr_eval, Nat.mul_zero, Nat.add_zero, shifted, List.map_id,
          LoopRecordHistory.iteration] using! (rowShape i inside).2.2.symm
      have shape : ∀ i < (result.context env).count,
          result.body = (histories i).records.map Prod.fst :=
        fun i inside ↦ (rowShape i inside).1.symm
      exact ⟨fun i ↦ LoopBodyLowering.recordOutcome (histories i),
        LoopRecordHistory.known env result histories shape (fun i inside ↦ (rowShape i inside).2.1),
        exactRows.symm.trans (LoopRecordHistory.actual_eq env result histories shape)⟩

#verify_clean produce
#verify_clean Rows.history
#verify_clean Rows.range

end FormalRV.Compile.RecursiveRecordRows
