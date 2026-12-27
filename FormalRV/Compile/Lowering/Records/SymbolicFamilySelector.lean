import FormalRV.Compile.Lowering.Records.SymbolicFamilyWriter
import FormalRV.Compile.Lowering.Records.SymbolicFamilyOrder

/-!
# Origin-aware symbolic lookup over scalar and loop histories

This module gives origin-aware symbolic lookup over mixed scalar and loop histories (`readOne`, `resolve`,
with results `EntryRead` and `Read`). The single-writer and iteration-ordered multi-writer producers share the
same newest-writer barriers and semantic relocation theorem (`EntryRead.latest`, `Read.history`,
`Read.lookup`, `shift_writes`, `EntryRead.placed_latest`, `Read.placed_history`, `Read.placed_lookup`).
Unsupported or uncertain newer histories stop resolution.
-/

namespace FormalRV.Compile.SymbolicFamilySelector

open FormalRV.QParamPPM (CReg)
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SymbolicSelectorRange (Bound Holds)
open RecordFamilies (Family)

inductive EntryRead (scope : List Bound) (reg : CReg) (index : IdxExpr) :
    ScopedRecordOrigins.Export → Option (Band × Nat) → Type where
  | scalar (entry : SymbolicRecordLookup.Entry) (depth : Nat) (result : Option (Band × Nat))
      (accepted : ScopedRecordOrigins.readOne reg index ⟨.scalar entry, depth⟩ = .ok result) :
      EntryRead scope reg index ⟨.scalar entry, depth⟩ result
  | family (family : Family) (depth : Nat) (receipt : Receipt scope family reg index) :
      EntryRead scope reg index ⟨.loop family, depth⟩ (some (receipt.band, depth))
  | ordered (family : Family) (depth : Nat)
      (receipt : SymbolicFamilyOrder.Receipt scope family reg index) :
      EntryRead scope reg index ⟨.loop family, depth⟩ (some (receipt.writer.band, depth))
  | empty (family : Family) (depth : Nat)
      (checked : SymbolicSelectorRange.leq family.upper family.lower = true) :
      EntryRead scope reg index ⟨.loop family, depth⟩ none

def readOne (scope : List Bound) (reg : CReg) (index : IdxExpr)
    (entry : ScopedRecordOrigins.Export) :
    Except Unit (Σ result, EntryRead scope reg index entry result) :=
  match entry with
  | ⟨.scalar scalar, depth⟩ =>
      match accepted : ScopedRecordOrigins.readOne reg index ⟨.scalar scalar, depth⟩ with
      | .error message => .error message
      | .ok result => .ok ⟨result, .scalar scalar depth result accepted⟩
  | ⟨.loop family, depth⟩ =>
      if checked : SymbolicSelectorRange.leq family.upper family.lower = true then
        .ok ⟨none, .empty family depth checked⟩
      else match produce scope family reg index with
      | none => match SymbolicFamilyOrder.produce scope family reg index with
        | none => .error ()
        | some receipt =>
            .ok ⟨some (receipt.writer.band, depth), .ordered family depth receipt⟩
      | some receipt => .ok ⟨some (receipt.band, depth), .family family depth receipt⟩

theorem EntryRead.latest (read : EntryRead scope reg index entry result) (env : Environment)
    (valid : Holds env scope) (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env entry.entry actual) :
    RecordLedger.latest reg (env.eval index) actual = result.map (fun pair ↦ pair.1.at env) := by
  cases read with
  | scalar entry depth result accepted =>
      have found := ScopedRecordOrigins.readOne_sound env reg index _ result accepted
      have selected := RecordFamilies.readOne_sound env reg index _ actual represented _ found {}
      cases result <;> cases found : RecordLedger.latest reg (env.eval index) actual <;>
        simp_all [RecordLedger.lookup]
  | family family depth receipt =>
      obtain ⟨taken, known, rfl⟩ := represented
      exact receipt.latest env valid taken known
  | ordered family depth receipt =>
      obtain ⟨taken, known, rfl⟩ := represented
      exact receipt.latest env valid taken known
  | empty family depth checked =>
      obtain ⟨taken, _, rfl⟩ := represented
      have zero : (family.context env).count = 0 :=
        Nat.sub_eq_zero_of_le (SymbolicSelectorRange.leq_sound checked env)
      simp [RecordFamilies.writes, zero, LoopRecordSummary.executed, RecordLedger.latest]

inductive Read (scope : List Bound) (reg : CReg) (index : IdxExpr) :
    List ScopedRecordOrigins.Export → Option (Band × Nat) → Type where
  | nil : Read scope reg index [] none
  | hit (head : EntryRead scope reg index entry (some pair)) :
      Read scope reg index (entry :: rest) (some pair)
  | miss (head : EntryRead scope reg index entry none)
      (tail : Read scope reg index rest result) : Read scope reg index (entry :: rest) result

def resolve (scope : List Bound) (reg : CReg) (index : IdxExpr) :
    (entries : List ScopedRecordOrigins.Export) →
      Except Unit (Σ result, Read scope reg index entries result)
  | [] => .ok ⟨none, .nil⟩
  | entry :: rest => do
      let ⟨result, proof⟩ ← readOne scope reg index entry
      match result, proof with
      | some pair, proof => return ⟨some pair, .hit proof⟩
      | none, proof =>
          let ⟨result, tail⟩ ← resolve scope reg index rest
          return ⟨result, .miss proof tail⟩

theorem Read.history (read : Read scope reg index entries result) (env : Environment)
    (valid : Holds env scope) (actual : List (RecordFamilies.Export × List RecordLedger.Write))
    (shape : actual.map Prod.fst = ScopedRecordOrigins.erase entries)
    (represented : ∀ item ∈ actual, RecordFamilies.Represents env item.1 item.2) :
    RecordLedger.latest reg (env.eval index) (RecordFamilies.history actual) =
      result.map (fun pair ↦ pair.1.at env) := by
  induction read generalizing actual with
  | nil =>
      have empty : actual = [] := List.map_eq_nil_iff.mp shape
      subst actual
      rfl
  | @hit entry pair rest head =>
      cases actual with
      | nil => simp [ScopedRecordOrigins.erase] at shape
      | cons item tail =>
          have equal : item.1 = entry.entry := (List.cons.inj shape).1
          have selected := head.latest env valid item.2
            (by rw [← equal]; exact represented item (by simp))
          simp only [RecordFamilies.history, List.flatMap_cons, RecordLedger.latest_append,
            selected, Option.map_some, Option.orElse_some]
  | @miss entry rest result head tail ih =>
      cases actual with
      | nil => simp [ScopedRecordOrigins.erase] at shape
      | cons item older =>
          have equal : item.1 = entry.entry := (List.cons.inj shape).1
          have selected := head.latest env valid item.2
            (by rw [← equal]; exact represented item (by simp))
          have tail := ih older (List.cons.inj shape).2
            (fun item member ↦ represented item (by simp [member]))
          simpa only [RecordFamilies.history, List.flatMap_cons, RecordLedger.latest_append,
            selected, Option.map_none, Option.orElse] using! tail

theorem Read.lookup (read : Read scope reg index entries (some pair)) (env : Environment)
    (valid : Holds env scope) (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env (ScopedRecordOrigins.erase entries) records) :
    records.lookup reg (env.eval index) = some (pair.1.at env) := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  rw [same, RecordLedger.lookup, read.history env valid actual shape represented]
  rfl

theorem shift_writes (env : Environment) (offset : IdxExpr) (entry : RecordFamilies.Export)
    (taken : RecordFamilies.Outcomes) :
    RecordFamilies.writes env (ScopedRecordOrigins.shift offset entry) taken =
      (RecordFamilies.writes env entry taken).map (RecordLedger.shifted (env.eval offset)) := by
  cases entry with
  | scalar entry =>
      cases outcome : taken 0 0 <;>
        simp [ScopedRecordOrigins.shift, RecordFamilies.writes, SymbolicRecordLookup.writes,
          outcome, RecordLedger.shifted, ProgramRelocation.band, Band.at,
          Environment.eval, nexpr_eval]
  | loop family =>
      simp only [ScopedRecordOrigins.shift, RecordFamilies.writes, Family.context, Family.sites,
        List.map_map, Environment.eval, nexpr_eval]
      congr 1
      funext write
      simp [RecordLedger.shifted, Nat.add_assoc]

theorem EntryRead.placed_latest (read : EntryRead scope reg index entry result)
    (env : Environment) (valid : Holds env scope) (offset : IdxExpr) (above : Nat)
    (actual : List RecordLedger.Write)
    (represented : RecordFamilies.Represents env
      (ScopedRecordOrigins.move offset above entry).entry actual) :
    RecordLedger.latest reg (env.eval index) actual =
      result.map (fun pair ↦ (ScopedRecordOrigins.movePair offset above pair).1.at env) := by
  have origin : ∀ pair ∈ result, pair.2 = entry.depth := by
    cases read with
    | family | ordered | empty => simp
    | scalar entry depth result accepted =>
        cases found : SymbolicRecordLookup.resolve reg index [entry] with
        | error message =>
            simp [ScopedRecordOrigins.readOne, found, Except.bind, Bind.bind] at accepted
        | ok band =>
            cases band <;>
              simp only [ScopedRecordOrigins.readOne, found, Except.bind, Bind.bind,
                Except.pure, Pure.pure, Option.map_none, Option.map_some, Except.ok.injEq]
                at accepted <;>
              rw [← accepted] <;> simp
  by_cases moved : above < entry.depth
  · obtain ⟨taken, known, rfl⟩ := represented
    have original : RecordFamilies.Known env entry.entry taken := by
      have law : RecordFamilies.Known env (ScopedRecordOrigins.shift offset entry.entry) taken =
          RecordFamilies.Known env entry.entry taken := by cases entry.entry <;> rfl
      simpa only [ScopedRecordOrigins.move, moved, ↓reduceIte, law] using! known
    have equal := read.latest env valid (RecordFamilies.writes env entry.entry taken)
      ⟨taken, original, rfl⟩
    simp only [ScopedRecordOrigins.move, moved, ↓reduceIte, shift_writes,
      RecordLedger.latest_shifted, equal]
    cases result with
    | none => rfl
    | some pair =>
        have depth := origin pair (by simp)
        simp only [Option.map_some, ScopedRecordOrigins.movePair, depth, moved, ↓reduceIte]
        rfl
  · have equal := read.latest env valid actual
      (by simpa only [ScopedRecordOrigins.move, moved, ↓reduceIte] using! represented)
    rw [equal]
    cases result with
    | none => rfl
    | some pair =>
        have depth := origin pair (by simp)
        simp only [Option.map_some, ScopedRecordOrigins.movePair, depth, moved, ↓reduceIte]

theorem Read.placed_history (read : Read scope reg index entries result) (env : Environment)
    (valid : Holds env scope) (offset : IdxExpr) (above : Nat)
    (actual : List (RecordFamilies.Export × List RecordLedger.Write))
    (shape : actual.map Prod.fst =
      ScopedRecordOrigins.erase (entries.map (ScopedRecordOrigins.move offset above)))
    (represented : ∀ item ∈ actual, RecordFamilies.Represents env item.1 item.2) :
    RecordLedger.latest reg (env.eval index) (RecordFamilies.history actual) =
      result.map (fun pair ↦ (ScopedRecordOrigins.movePair offset above pair).1.at env) := by
  induction read generalizing actual with
  | nil =>
      have empty : actual = [] := List.map_eq_nil_iff.mp shape
      subst actual
      rfl
  | @hit entry pair rest head =>
      cases actual with
      | nil => simp [ScopedRecordOrigins.erase] at shape
      | cons item tail =>
          have equal : item.1 = (ScopedRecordOrigins.move offset above entry).entry :=
            (List.cons.inj shape).1
          have selected := head.placed_latest env valid offset above item.2
            (by rw [← equal]; exact represented item (by simp))
          simp only [RecordFamilies.history, List.flatMap_cons, RecordLedger.latest_append,
            selected, Option.map_some, Option.orElse_some]
  | @miss entry rest result head tail ih =>
      cases actual with
      | nil => simp [ScopedRecordOrigins.erase] at shape
      | cons item older =>
          have equal : item.1 = (ScopedRecordOrigins.move offset above entry).entry :=
            (List.cons.inj shape).1
          have selected := head.placed_latest env valid offset above item.2
            (by rw [← equal]; exact represented item (by simp))
          have tail := ih older (List.cons.inj shape).2
            (fun item member ↦ represented item (by simp [member]))
          simpa only [RecordFamilies.history, List.flatMap_cons, RecordLedger.latest_append,
            selected, Option.map_none, Option.orElse] using! tail

theorem Read.placed_lookup (read : Read scope reg index entries (some pair)) (env : Environment)
    (valid : Holds env scope) (offset : IdxExpr) (above : Nat)
    (records : ExecutionSimulation.Records)
    (tracked : RecordFamilies.Tracks env
      (ScopedRecordOrigins.erase (entries.map (ScopedRecordOrigins.move offset above))) records) :
    records.lookup reg (env.eval index) =
      some ((ScopedRecordOrigins.movePair offset above pair).1.at env) := by
  obtain ⟨actual, initial, shape, represented, same⟩ := tracked
  rw [same, RecordLedger.lookup,
    read.placed_history env valid offset above actual shape represented]
  rfl

#verify_clean readOne
#verify_clean EntryRead.latest
#verify_clean resolve
#verify_clean Read.history
#verify_clean Read.lookup
#verify_clean shift_writes
#verify_clean EntryRead.placed_latest
#verify_clean Read.placed_history
#verify_clean Read.placed_lookup

end FormalRV.Compile.SymbolicFamilySelector
