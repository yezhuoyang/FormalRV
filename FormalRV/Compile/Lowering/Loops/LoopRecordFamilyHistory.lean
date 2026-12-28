import FormalRV.Compile.Lowering.Loops.LoopRecordOutcomes
import FormalRV.Compile.Lowering.Records.RecordFamilies
import FormalRV.Compile.Lowering.Calls.CallReturn
import FormalRV.Compile.Lowering.Walk.EnvironmentTransport

/-!
# Record-family semantics from per-iteration histories

This module gives record-family semantics independent of a particular body compiler: per-iteration
scalar histories establish the exact retained family, including duplicate and skipped measurement
rows. `iteration`, `slot`, `row` and `actual` describe each iteration's rows, `row_eq`, `actual_eq`,
`known` and `tracked` relate them to the family, and `exportsAt`, `exported_row`, `execute_eq` and
`sequential_tracked` cover the exported rows and sequential execution. The declarations share the
namespace `LoopRecordHistory`.
-/

namespace FormalRV.Compile.LoopRecordHistory

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordFamilies (Family)
open ContextHistory (History)
open LoopBodyLowering (recordOutcome)

/-- Enumerating body sites preserves the original history order and duplicates. -/
theorem flatMap_sites (items : List α) (fallback : α) (f : α → List β) :
    (List.range items.length).flatMap (fun s ↦ f (items[s]?.getD fallback)) =
      items.flatMap f := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simpa only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map, Function.comp_def, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ] using congrArg (f item ++ ·) ih

def iteration (env : Environment) (family : Family) (i : Nat) : Environment :=
  EnvironmentTransport.bind env family.binder (env.eval family.lower + i)

def slot (env : Environment) (family : Family) (i : Nat) : Nat :=
  env.eval family.base + i * env.eval family.pitch

def row (env : Environment) (family : Family) (i : Nat) (history : History) :
    List RecordLedger.Write :=
  (SymbolicRecordLookup.history (iteration env family i) history.records).map
    (RecordLedger.shifted (slot env family i))

def actual (env : Environment) (family : Family) (histories : Nat → History) :
    List RecordLedger.Write :=
  (List.range (family.context env).count).reverse.flatMap (fun i ↦ row env family i (histories i))

theorem iteration_eval (env : Environment) (family : Family) (i : Nat) (x : IdxExpr) :
    (iteration env family i).eval x = x.eval
      (Symbolic.Env.update (family.context env).vars family.binder (env.eval family.lower + i))
      env.arrays := by
  have vars : (fun name ↦ ((iteration env family i).vars.lookup name).getD 0) =
      Symbolic.Env.update (family.context env).vars family.binder (env.eval family.lower + i) := by
    funext name
    by_cases same : name = family.binder
    · simp [iteration, EnvironmentTransport.bind, Symbolic.Env.update, same]
    · simp [iteration, EnvironmentTransport.bind, Symbolic.Env.update, List.lookup, same,
        beq_eq_false_iff_ne.mpr same, RecordFamilies.Family.context]
  simp only [Environment.eval, vars]
  rfl

def fallback : SymbolicRecordLookup.Entry := ⟨.c, .lit 0, ⟨.lit 0, .lit 0⟩, false⟩

theorem site (env : Environment) (family : Family) (i s : Nat) (history : History)
    (shape : family.body = history.records.map Prod.fst) :
    (SymbolicLoopRecords.cell (family.context env) family.entry
      (fun _ ↦ recordOutcome history) i s).map (RecordLedger.shifted (env.eval family.base)) =
    (SymbolicRecordLookup.writes (iteration env family i)
      (history.records[s]?.getD (fallback, false)).1
      (history.records[s]?.getD (fallback, false)).2).map
        (RecordLedger.shifted (slot env family i)) := by
  have entry : family.entry s = (history.records[s]?.getD (fallback, false)).1 := by
    simp only [RecordFamilies.Family.entry, shape, List.getElem?_map]
    cases history.records[s]? <;> rfl
  have outcome : recordOutcome history s =
      (history.records[s]?.getD (fallback, false)).2 := by
    unfold recordOutcome
    cases history.records[s]? <;> rfl
  rw [SymbolicLoopRecords.cell, entry, outcome]
  cases h : (history.records[s]?.getD (fallback, false)).2 with
  | false => simp [SymbolicRecordLookup.writes]
  | true =>
      simp only [ite_true, SymbolicRecordLookup.writes, List.map_cons, List.map_nil]
      congr 1
      simp only [RecordLedger.shifted, iteration_eval, SymbolicLoopRecords.pairs, entry,
        RecordFamilies.Family.context, ResourcePitch.band, slot,
        FormalRV.QParamQEC.Syntax.Band.at, Nat.zero_add, Nat.add_assoc]

theorem row_eq (env : Environment) (family : Family) (i : Nat) (history : History)
    (shape : family.body = history.records.map Prod.fst) :
    row env family i history =
      (family.sites.flatMap (SymbolicLoopRecords.cell (family.context env) family.entry
        (fun _ ↦ recordOutcome history) i)).map
          (RecordLedger.shifted (env.eval family.base)) := by
  rw [List.map_flatMap]
  simp_rw [site env family i _ history shape]
  change row env family i history =
    (List.range family.body.length).flatMap _
  rw [shape, List.length_map]
  rw [flatMap_sites history.records (fallback, false)
    (fun item ↦ (SymbolicRecordLookup.writes (iteration env family i) item.1 item.2).map
      (RecordLedger.shifted (slot env family i)))]
  simp only [row, SymbolicRecordLookup.history, List.map_flatMap]

theorem actual_eq (env : Environment) (family : Family) (histories : Nat → History)
    (shape : ∀ i < (family.context env).count, family.body = (histories i).records.map Prod.fst) :
    actual env family histories = RecordFamilies.writes env (.loop family)
      (fun i ↦ recordOutcome (histories i)) := by
  simp only [actual, RecordFamilies.writes, LoopRecordSummary.executed, List.map_flatMap]
  apply List.flatMap_congr
  intro i member
  simpa only [List.map_flatMap] using!
    row_eq env family i (histories i) (shape i (List.mem_range.mp (List.mem_reverse.mp member)))

theorem known (env : Environment) (family : Family) (histories : Nat → History)
    (shape : ∀ i < (family.context env).count, family.body = (histories i).records.map Prod.fst)
    (executes : ∀ i < (family.context env).count, ∀ item ∈ (histories i).records,
      item.1.certain = true → item.2 = true) :
    RecordFamilies.Known env (.loop family) (fun i ↦ recordOutcome (histories i)) := by
  intro s member certain i inside
  have bound : s < (histories i).records.length := by
    simpa only [RecordFamilies.Family.sites, shape i inside, List.length_map,
      List.mem_range] using member
  have entry : family.entry s = (histories i).records[s].1 := by
    simp [RecordFamilies.Family.entry, shape i inside, bound]
  have yes := executes i inside (histories i).records[s] (List.getElem_mem bound)
    (by simpa only [entry] using certain)
  simpa [recordOutcome, bound] using yes

/-- Applying the translated body histories establishes the retained family in the caller. -/
theorem tracked (env : Environment) (family : Family) (histories : Nat → History)
    (shape : ∀ i < (family.context env).count, family.body = (histories i).records.map Prod.fst)
    (executes : ∀ i < (family.context env).count, ∀ item ∈ (histories i).records,
      item.1.certain = true → item.2 = true)
    (before : RecordFamilies.Tracks env exports records) :
    RecordFamilies.Tracks env (.loop family :: exports)
      (RecordLedger.apply (actual env family histories) records) := by
  rw [actual_eq env family histories shape]
  exact before.push (known env family histories shape executes)

def arguments (family : Family) (trip : IdxExpr) : List (String × IdxExpr) :=
  [(family.binder, .add family.lower trip)]

def offset (family : Family) (trip : IdxExpr) : IdxExpr :=
  .add family.base (.mul trip family.pitch)

def exportsAt (family : Family) (trip : IdxExpr) : List SymbolicRecordLookup.Entry :=
  family.body.map (CallReturn.record (arguments family trip) (offset family trip))

/-- The returned syntax shifts only newly exported records and substitutes the loop binder
simultaneously. An outer variable with the same name is evaluated before that substitution. -/
theorem exported_row (env : Environment) (family : Family) (trip : IdxExpr) (history : History) :
    SymbolicRecordLookup.history env
      (history.records.map (CallReturn.recordChunk (arguments family trip) (offset family trip))) =
        row env family (env.eval trip) history := by
  rw [CallReturn.record_history]
  rfl

theorem exported_shape (family : Family) (trip : IdxExpr) (history : History)
    (shape : family.body = history.records.map Prod.fst) :
    exportsAt family trip =
      (history.records.map
        (CallReturn.recordChunk (arguments family trip) (offset family trip))).map
        Prod.fst := by
  simp only [exportsAt, shape, List.map_map, CallReturn.recordChunk, Function.comp_def]

def execute (env : Environment) (family : Family) (histories : Nat → History) :
    Nat → ExecutionSimulation.Records → ExecutionSimulation.Records
  | 0, before => before
  | count + 1, before =>
      RecordLedger.apply (row env family count (histories count))
        (execute env family histories count before)

theorem execute_eq (env : Environment) (family : Family) (histories : Nat → History)
    (count : Nat) (before : ExecutionSimulation.Records) :
    execute env family histories count before = RecordLedger.apply
      ((List.range count).reverse.flatMap (fun i ↦ row env family i (histories i))) before := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [execute, List.range_succ, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, RecordLedger.apply_append, ih]

/-- Sequential iterations, including the empty loop, establish the retained record family. -/
theorem sequential_tracked (env : Environment) (family : Family) (histories : Nat → History)
    (shape : ∀ i < (family.context env).count, family.body = (histories i).records.map Prod.fst)
    (executes : ∀ i < (family.context env).count, ∀ item ∈ (histories i).records,
      item.1.certain = true → item.2 = true)
    (before : RecordFamilies.Tracks env exports records) :
    RecordFamilies.Tracks env (.loop family :: exports)
      (execute env family histories (family.context env).count records) := by
  rw [execute_eq]
  exact tracked env family histories shape executes before

#verify_clean flatMap_sites
#verify_clean iteration_eval
#verify_clean site
#verify_clean row_eq
#verify_clean actual_eq
#verify_clean known
#verify_clean tracked
#verify_clean exported_row
#verify_clean exported_shape
#verify_clean execute_eq
#verify_clean sequential_tracked

end FormalRV.Compile.LoopRecordHistory
