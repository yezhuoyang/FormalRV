import FormalRV.Compile.Lowering.Records.SymbolicRecordLookup
import FormalRV.Compile.Source.SourceComposition

/-!
# Symbolic export ledger versus source-directed replay

This module connects a symbolic export ledger to the source-directed replay producer: `Tracks`
relates the ledger to a cursor, preserved by `Tracks.empty`, `Tracks.write`, `Tracks.reserve` and
`Tracks.prepare`, and `selector` resolves record selectors through it, with `conditionalFrame` the
emitted conditional. Different incoming branches may have different taken writes, initial records
and active ancilla ports, so a successful lookup must be valid on all those histories and cannot
silently choose one branch's old value.
-/

namespace FormalRV.Compile.RecordComposition

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band CodeBlock)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment GroundFactor)
open GuardedPreparationCursor (Cursor)
open SymbolicRecordLookup (Entry history resolve)

def Tracks (env : Environment) (entries : List Entry) (cursor : Cursor) : Prop :=
  ∃ actual initial, actual.map Prod.fst = entries ∧
    (∀ item ∈ actual, item.1.certain = true → item.2 = true) ∧
    cursor.records.lookup = (RecordLedger.apply (history env actual) initial).lookup

theorem Tracks.empty (env : Environment) (cursor : Cursor) : Tracks env [] cursor :=
  ⟨[], cursor.records, rfl, by simp, rfl⟩

theorem Tracks.write (env : Environment) (entries : List Entry) (cursor : Cursor)
    (tracked : Tracks env entries cursor) (entry : Entry) (taken : Bool)
    (certain : entry.certain = true → taken = true) :
    Tracks env (entry :: entries)
      (cursor.write taken entry.reg (env.eval entry.index) (entry.band.at env)) := by
  obtain ⟨actual, initial, shape, known, records⟩ := tracked
  refine ⟨(entry, taken) :: actual, initial, by simp [shape], ?_, ?_⟩
  · intro item hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact certain
    · exact known item hi
  · cases taken <;>
      simp [Cursor.write, history, SymbolicRecordLookup.writes, RecordLedger.apply,
        ExecutionSimulation.Records.bind, records]

theorem Tracks.reserve (env : Environment) (entries : List Entry) (cursor : Cursor)
    (tracked : Tracks env entries cursor) (count : Nat) :
    Tracks env entries (DynamicPreparationMatch.reserve cursor count) := tracked

theorem Tracks.prepare (env : Environment) (entries : List Entry) (cursor : Cursor)
    (tracked : Tracks env entries cursor) (taken : Bool) (species : MagicSpecies) (source : Nat) :
    Tracks env entries (cursor.prepare taken species source) := tracked

theorem selector (env : Environment) (entries : List Entry) (cursor : Cursor)
    (tracked : Tracks env entries cursor) (reg : CReg) (index : IdxExpr) (band : Band)
    (accepted : resolve reg index entries = .ok (some band)) :
    cursor.records.lookup reg (env.eval index) = some (band.at env) := by
  obtain ⟨actual, initial, shape, known, records⟩ := tracked
  rw [records]
  exact SymbolicRecordLookup.selector env reg index actual initial known band (shape ▸ accepted)

def conditionalFrame (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (site : CSite)
    (factors : List PFactorS) (target : List GroundFactor) (before : List Cursor)
    (env : Environment) (entries : List Entry) (index : IdxExpr) (band : Band)
    (indexed : ctx.index site.idx = env.eval index)
    (tracked : ∀ c ∈ before, Tracks env entries c)
    (accepted : resolve site.reg index entries = .ok (some band))
    (grounded : ∀ c ∈ before,
      ExecutionMatch.groundSource code c.addressing ctx factors = some target) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.cond site (.frameP factors))
      before [.atom (.conditional (band.at env) target)] before := by
  apply SourceComposition.Derivation.conditionalFrame
  induction before with
  | nil => exact .nil
  | cons c rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.conditional
        · change c.records.lookup site.reg (ctx.index site.idx) = some (band.at env)
          rw [indexed]
          exact selector env entries c (tracked c (by simp)) site.reg index band accepted
        · exact grounded c (by simp)
      · exact ih (fun c hc ↦ tracked c (by simp [hc]))
          (fun c hc ↦ grounded c (by simp [hc]))

/-- Allocation order is accounted for by the cursor's separate record ceiling. Binding
tracking is extensional in lookup, so unrelated writes cannot invalidate an old binding. -/
theorem apply_lookup_congr (writes : List RecordLedger.Write)
    (before after : ExecutionSimulation.Records) (same : before.lookup = after.lookup) :
    (RecordLedger.apply writes before).lookup = (RecordLedger.apply writes after).lookup := by
  funext reg index
  rw [RecordLedger.lookup, RecordLedger.lookup, same]

theorem Tracks.transport (tracked : Tracks env entries before)
    (same : after.records.lookup = before.records.lookup) : Tracks env entries after := by
  obtain ⟨actual, initial, shape, known, lookup⟩ := tracked
  exact ⟨actual, initial, shape, known, same.trans lookup⟩

#verify_clean apply_lookup_congr
#verify_clean Tracks.transport
#verify_clean selector
#verify_clean conditionalFrame
#verify_clean Tracks.empty
#verify_clean Tracks.write
#verify_clean Tracks.reserve
#verify_clean Tracks.prepare

end FormalRV.Compile.RecordComposition
