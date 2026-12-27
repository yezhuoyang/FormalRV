import FormalRV.Compile.Lowering.Walk.Loop.LoopReentryContext
import FormalRV.Compile.Lowering.Records.RecordFamilies

/-!
# Loop-effect masks on retained record families

Loop effects invalidate only the record namespaces a body can write. `mask` keeps the shape of scalar and
retained-family entries but makes affected rows uncertain (`outcomes`, `entry`, `known`, `cell`). Filtered
actual histories (`masked`, `masked_writes`, `history`) prove safe re-entry on every branch, including
mixed-register and overlapping writer families (`reenter`); `mask_twice` shows that masking is idempotent.
-/

namespace FormalRV.Compile.EffectRecordFamilies

open TranslationValidation (Environment)
open SourceEffects (Flags Keeps)
open RecordFamilies (Family Export Outcomes Known writes Represents Tracks)
open GuardedPreparationCursor (Cursor)

def mask (effects : Flags) : Export → Export
  | .scalar entry => .scalar (EffectLoopEntry.record effects entry)
  | .loop family => .loop { family with body := family.body.map (EffectLoopEntry.record effects) }

def outcomes (effects : Flags) : Export → Outcomes → Outcomes
  | .scalar entry, taken => fun i s ↦ taken i s && !(effects.record entry.reg)
  | .loop family, taken => fun i s ↦ taken i s && !(effects.record (family.entry s).reg)

theorem entry (effects : Flags) (family : Family) (site : Nat) :
    ({ family with body := family.body.map (EffectLoopEntry.record effects) } : Family).entry site =
      EffectLoopEntry.record effects (family.entry site) := by
  simp only [Family.entry, List.getElem?_map]
  cases family.body[site]? with
  | none =>
      cases effect : effects.record .c <;> simp [EffectLoopEntry.record, LoopEntry.record, effect]
  | some item => rfl

theorem known (env : Environment) (effects : Flags) (item : Export) (taken : Outcomes)
    (valid : Known env item taken) :
    Known env (mask effects item) (outcomes effects item taken) := by
  cases item with
  | scalar item =>
      cases effect : effects.record item.reg <;>
        simp_all [Known, mask, outcomes, EffectLoopEntry.record, LoopEntry.record]
  | loop family =>
      intro site member certain i inside
      have certain : (EffectLoopEntry.record effects (family.entry site)).certain = true := by
        simpa only [mask, entry] using! certain
      have member : site ∈ family.sites := by
        simpa only [mask, Family.sites, List.length_map] using! member
      cases effect : effects.record (family.entry site).reg with
      | true => simp [EffectLoopEntry.record, effect, LoopEntry.record] at certain
      | false =>
          have original : (family.entry site).certain = true := by
            simpa [EffectLoopEntry.record, effect] using! certain
          have ran := valid site member original i inside
          simpa [outcomes, effect] using! ran

theorem cell (effects : Flags) (ctx : SymbolicLoopRecords.Context) (family : Family)
    (taken : Outcomes) (i site : Nat) :
    SymbolicLoopRecords.cell ctx
      ({ family with body := family.body.map (EffectLoopEntry.record effects) } : Family).entry
      (outcomes effects (.loop family) taken) i site =
        (SymbolicLoopRecords.cell ctx family.entry taken i site).filter
          (fun w ↦ !(effects.record w.reg)) := by
  cases ran : taken i site <;> cases effect : effects.record (family.entry site).reg <;>
    simp [SymbolicLoopRecords.cell, SymbolicLoopRecords.pairs, outcomes, entry,
      EffectLoopEntry.record, ran, effect]

theorem masked_writes (env : Environment) (effects : Flags) (item : Export) (taken : Outcomes) :
    writes env (mask effects item) (outcomes effects item taken) =
      (writes env item taken).filter (fun w ↦ !(effects.record w.reg)) := by
  cases item with
  | scalar item =>
      cases ran : taken 0 0 <;> cases effect : effects.record item.reg <;>
        simp [writes, mask, outcomes, SymbolicRecordLookup.writes, EffectLoopEntry.record,
          LoopEntry.record, ran, effect]
  | loop family =>
      simp only [writes, mask, Family.context, Family.sites, List.length_map,
        LoopRecordSummary.executed, List.filter_map, List.filter_flatMap,
        Function.comp_def, RecordLedger.shifted]
      congr 1
      apply List.flatMap_congr
      intro i _
      apply List.flatMap_congr
      intro site _
      exact cell effects (family.context env) family taken i site

theorem represented (valid : Represents env item actual) :
    Represents env (mask effects item) (actual.filter (fun w ↦ !(effects.record w.reg))) := by
  obtain ⟨taken, valid, rfl⟩ := valid
  exact ⟨outcomes effects item taken, known env effects item taken valid,
    (masked_writes env effects item taken).symm⟩

def masked (effects : Flags) (item : Export × List RecordLedger.Write) :=
  (mask effects item.1, item.2.filter (fun w ↦ !(effects.record w.reg)))

theorem history (effects : Flags) (actual : List (Export × List RecordLedger.Write)) :
    RecordFamilies.history (actual.map (masked effects)) =
      (RecordFamilies.history actual).filter (fun w ↦ !(effects.record w.reg)) := by
  simp [RecordFamilies.history, List.flatMap_map, masked, List.filter_flatMap]

theorem reenter (env : Environment) (effects : Flags) (entries : List Export)
    (before after : Cursor) (keeps : Keeps effects before.matching after.matching)
    (tracked : Tracks env entries before.records) :
    Tracks env (entries.map (mask effects)) after.records := by
  obtain ⟨actual, initial, shape, valid, lookup⟩ := tracked
  refine ⟨actual.map (masked effects), after.records, ?_, ?_, ?_⟩
  · simp only [List.map_map, masked, Function.comp_def, ← shape]
  · intro item member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact represented (valid original originalMember)
  · funext reg index
    rw [RecordLedger.lookup, history, EffectLoopEntry.masked_latest]
    cases effect : effects.record reg with
    | true => simp
    | false =>
        have old := congrFun (congrFun lookup reg) index
        rw [RecordLedger.lookup] at old
        have same := congrFun (keeps.records reg effect) index
        cases found : RecordLedger.latest reg index (RecordFamilies.history actual) with
        | none => simp
        | some pair => simpa only [effect, Bool.false_eq_true, ite_false, found,
            Option.orElse_some] using! same.trans old

theorem mask_twice (effects : Flags) (item : Export) :
    mask effects (mask effects item) = mask effects item := by
  cases item <;> simp [mask, List.map_map, Function.comp_def, LoopReentryContext.record_twice]

#verify_clean entry
#verify_clean known
#verify_clean cell
#verify_clean masked_writes
#verify_clean represented
#verify_clean history
#verify_clean reenter
#verify_clean mask_twice

end FormalRV.Compile.EffectRecordFamilies
