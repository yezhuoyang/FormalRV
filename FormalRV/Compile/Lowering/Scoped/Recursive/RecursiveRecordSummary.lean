import FormalRV.Compile.Lowering.Walk.RecordFamilyGuards
import FormalRV.Compile.Lowering.Walk.EnvironmentTransport

/-!
# Retained recursive record summaries

This module defines retained record summaries (`Summary`) with arbitrary nested ranges, sequential writes,
guarded execution and relocation, and the relation `Represents` between a summary and an actual write history.
Histories are newest first; syntax sequences run left to right. Bounds are evaluated outside the binder, and
each executing iteration has its own history. The environment-indexed reader `read` is a semantic checker, not
a compiler loop-unrolling rule; `read_sound`, `read_range_last` and `Tracks.selector` state its soundness.
-/

namespace FormalRV.Compile.RecursiveRecordSummary

open FormalRV.QParamPPM (CReg)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordLedger (Write latest)
open EnvironmentTransport (bind)

inductive Summary where
  | empty
  | barrier (registers : List CReg)
  | leaf (entry : RecordFamilies.Export)
  | seq (first second : Summary)
  | range (binder : String) (lo hi : IdxExpr) (body : Summary)
  | optional (body : Summary)
  | shift (base : IdxExpr) (body : Summary)

def iterations (chunks : Nat → List Write) (count : Nat) : List Write :=
  (List.range count).reverse.flatMap chunks

inductive Represents : Environment → Summary → List Write → Prop where
  | empty : Represents env .empty []
  | barrier (allowed : ∀ w ∈ actual, w.reg ∈ registers) :
      Represents env (.barrier registers) actual
  | leaf (valid : RecordFamilies.Represents env entry actual) :
      Represents env (.leaf entry) actual
  | seq (left : Represents env first a) (right : Represents env second b) :
      Represents env (.seq first second) (b ++ a)
  | range (chunks : Nat → List Write)
      (steps : ∀ i < env.eval hi - env.eval lo,
        Represents (bind env binder (env.eval lo + i)) body (chunks i)) :
      Represents env (.range binder lo hi body) (iterations chunks (env.eval hi - env.eval lo))
  | taken (body : Represents env inside actual) : Represents env (.optional inside) actual
  | skipped : Represents env (.optional inside) []
  | shift (body : Represents env inside actual) :
      Represents env (.shift base inside) (actual.map (RecordLedger.shifted (env.eval base)))

def first (newer older : Except Unit (Option TargetExecution.Pair)) :
    Except Unit (Option TargetExecution.Pair) :=
  match newer with
  | .error e => .error e
  | .ok (some pair) => .ok (some pair)
  | .ok none => older

def readList (reader : α → Except Unit (Option TargetExecution.Pair)) :
    List α → Except Unit (Option TargetExecution.Pair)
  | [] => .ok none
  | item :: rest => first (reader item) (readList reader rest)

def readLeaf (env : Environment) (reg : CReg) (index : Nat) :
    RecordFamilies.Export → Except Unit (Option TargetExecution.Pair)
  | .scalar entry =>
      if entry.reg = reg ∧ env.eval entry.index = index then
        if entry.certain then .ok (some (entry.band.at env)) else .error ()
      else .ok none
  | .loop family => RecordFamilies.readOne env reg (.lit index) (.loop family)

def read (env : Environment) (reg : CReg) (index : Nat) :
    Summary → Except Unit (Option TargetExecution.Pair)
  | .empty => .ok none
  | .barrier registers => if reg ∈ registers then .error () else .ok none
  | .leaf entry => readLeaf env reg index entry
  | .seq a b => first (read env reg index b) (read env reg index a)
  | .range binder lo hi body =>
      readList (fun i ↦ read (bind env binder (env.eval lo + i)) reg index body)
        (List.range (env.eval hi - env.eval lo)).reverse
  | .optional body => match read env reg index body with
      | .ok none => .ok none
      | _ => .error ()
  | .shift base body => (read env reg index body).map
      (Option.map (fun pair ↦ (env.eval base + pair.1, env.eval base + pair.2)))

theorem first_sound
    (newer : ∀ result, a = .ok result → latest reg index newerWrites = result)
    (older : ∀ result, b = .ok result → latest reg index olderWrites = result)
    (accepted : first a b = .ok result) :
    latest reg index (newerWrites ++ olderWrites) = result := by
  rw [RecordLedger.latest_append]
  cases a with
  | error e => cases accepted
  | ok found =>
      rw [newer found rfl]
      cases found with
      | none => exact older result accepted
      | some pair => exact Except.ok.inj accepted

theorem readList_sound (items : List α) (reader : α → Except Unit (Option TargetExecution.Pair))
    (chunks : α → List Write)
    (sound : ∀ item ∈ items, ∀ result, reader item = .ok result →
      latest reg index (chunks item) = result)
    (accepted : readList reader items = .ok result) :
    latest reg index (items.flatMap chunks) = result := by
  induction items generalizing result with
  | nil => exact Except.ok.inj accepted
  | cons item rest ih =>
      exact first_sound (sound item List.mem_cons_self)
        (fun result accepted ↦ ih (fun x member ↦ sound x (List.mem_cons_of_mem _ member)) accepted)
        accepted

theorem readLeaf_sound (valid : RecordFamilies.Represents env entry actual)
    (accepted : readLeaf env reg index entry = .ok result) :
    latest reg index actual = result := by
  cases entry with
  | scalar entry =>
      obtain ⟨taken, known, rfl⟩ := valid
      by_cases key : entry.reg = reg ∧ env.eval entry.index = index
      · by_cases certain : entry.certain = true
        · have active := known certain
          have equal : some (entry.band.at env) = result := by
            simpa [readLeaf, key, certain] using! accepted
          simpa [RecordFamilies.writes, SymbolicRecordLookup.writes, active, latest,
            RecordLedger.sameKey, key] using! equal
        · simp [readLeaf, key, certain] at accepted
      · have equal : none = result := by simpa [readLeaf, key] using! accepted
        cases outcome : taken 0 0 <;>
          simpa [RecordFamilies.writes, SymbolicRecordLookup.writes, latest,
            RecordLedger.sameKey, key, outcome] using! equal
  | loop family =>
      have checked := RecordFamilies.readOne_sound env reg (.lit index) (.loop family) actual
        valid result accepted ({} : ExecutionSimulation.Records)
      simpa [RecordLedger.lookup, Environment.eval, nexpr_eval] using! checked

theorem latest_outside {actual : List Write} {registers : List CReg}
    (allowed : ∀ w ∈ actual, w.reg ∈ registers)
    (outside : reg ∉ registers) : latest reg index actual = none := by
  apply RecordLedger.absent
  intro w member key
  exact outside (key.1 ▸ allowed w member)

theorem read_sound (valid : Represents env summary actual)
    (accepted : read env reg index summary = .ok result) : latest reg index actual = result := by
  induction valid generalizing result with
  | empty => exact Except.ok.inj accepted
  | barrier allowed =>
      simp only [read] at accepted
      split at accepted
      · contradiction
      · rename_i outside
        exact (latest_outside allowed outside).trans (Except.ok.inj accepted)
  | leaf valid => exact readLeaf_sound valid accepted
  | seq left right ia ib => exact first_sound (fun _ h ↦ ib h) (fun _ h ↦ ia h) accepted
  | range chunks steps ih =>
      exact readList_sound _ _ chunks
        (fun i member result checked ↦
          ih i (List.mem_range.mp (List.mem_reverse.mp member)) checked)
        accepted
  | taken body ih =>
      simp only [read] at accepted
      split at accepted <;> try contradiction
      rename_i checked
      exact (ih checked).trans (Except.ok.inj accepted)
  | skipped =>
      simp only [read] at accepted
      split at accepted <;> try contradiction
      exact Except.ok.inj accepted
  | @shift env inside actual base body ih =>
      rw [RecordLedger.latest_shifted]
      simp only [read] at accepted
      cases checked : read env reg index inside with
      | error e => simp [checked, Except.map] at accepted
      | ok found =>
          rw [ih checked]
          exact Except.ok.inj (by simpa only [checked, Except.map] using! accepted)

theorem read_range_last (count : env.eval hi - env.eval lo = n + 1)
    (selected : read (bind env binder (env.eval lo + n)) reg index body = .ok (some pair)) :
    read env reg index (.range binder lo hi body) = .ok (some pair) := by
  simp only [read, count, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, readList]
  rw [selected]
  rfl

def Tracks (env : Environment) (summary : Summary) (records : ExecutionSimulation.Records) : Prop :=
  ∃ actual initial, Represents env summary actual ∧
    records.lookup = (RecordLedger.apply actual initial).lookup

theorem Tracks.selector (tracked : Tracks env summary records)
    (accepted : read env reg index summary = .ok (some pair)) :
    records.lookup reg index = some pair := by
  obtain ⟨actual, initial, represented, same⟩ := tracked
  rw [same, RecordLedger.lookup, read_sound represented accepted]
  rfl

#verify_clean first_sound
#verify_clean readList_sound
#verify_clean readLeaf_sound
#verify_clean latest_outside
#verify_clean read_sound
#verify_clean read_range_last
#verify_clean Tracks.selector

end FormalRV.Compile.RecursiveRecordSummary
