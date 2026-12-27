import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSummary
import FormalRV.Compile.Lowering.Walk.Effect.EffectRecordFamilies

/-!
# Loop-effect masks on recursive record imports

Loop effects mask retained recursive imports without flattening ranges or optional histories. This module
defines the summary mask `mask` and the filtered history `history`, proves that the filter commutes with
iteration and shifting (`history_iterations`, `history_shift`), and proves `represented`, `reenter` and
`mask_twice`: exact filtered histories justify the masked context at every output cursor.
-/

namespace FormalRV.Compile.RecursiveRecordMask

open TranslationValidation (Environment)
open SourceEffects (Flags Keeps)
open RecursiveRecordSummary (Summary Represents Tracks iterations)
open RecordLedger (Write)
open GuardedPreparationCursor (Cursor)

def mask (effects : Flags) : Summary → Summary
  | .empty => .empty
  | .barrier registers => .barrier (registers.filter (fun reg ↦ !(effects.record reg)))
  | .leaf entry => .leaf (EffectRecordFamilies.mask effects entry)
  | .seq a b => .seq (mask effects a) (mask effects b)
  | .range binder lo hi body => .range binder lo hi (mask effects body)
  | .optional body => .optional (mask effects body)
  | .shift base body => .shift base (mask effects body)

def history (effects : Flags) (actual : List Write) : List Write :=
  actual.filter (fun w ↦ !(effects.record w.reg))

theorem history_iterations (effects : Flags) (chunks : Nat → List Write) (count : Nat) :
    history effects (iterations chunks count) =
      iterations (fun i ↦ history effects (chunks i)) count := by
  simp only [history, iterations, List.filter_flatMap]

theorem history_shift (effects : Flags) (amount : Nat) (actual : List Write) :
    history effects (actual.map (RecordLedger.shifted amount)) =
      (history effects actual).map (RecordLedger.shifted amount) := by
  induction actual with
  | nil => rfl
  | cons w rest ih =>
      cases effect : effects.record w.reg <;>
        simp_all [history, RecordLedger.shifted]

theorem represented (valid : Represents env summary actual) :
    Represents env (mask effects summary) (history effects actual) := by
  induction valid with
  | empty => exact .empty
  | barrier allowed =>
      apply Represents.barrier
      intro w member
      obtain ⟨present, kept⟩ := List.mem_filter.mp member
      exact List.mem_filter.mpr ⟨allowed w present, kept⟩
  | leaf valid => exact .leaf (EffectRecordFamilies.represented valid)
  | seq left right ia ib =>
      simpa only [mask, history, List.filter_append] using! Represents.seq ia ib
  | range chunks steps ih =>
      rw [history_iterations]
      exact .range (fun i ↦ history effects (chunks i)) ih
  | taken valid ih => exact .taken ih
  | skipped => exact .skipped
  | shift valid ih =>
      rw [history_shift]
      exact .shift ih

theorem reenter (env : Environment) (effects : Flags) (summary : Summary)
    (before after : Cursor) (keeps : Keeps effects before.matching after.matching)
    (tracked : Tracks env summary before.records) :
    Tracks env (mask effects summary) after.records := by
  obtain ⟨actual, initial, valid, lookup⟩ := tracked
  refine ⟨history effects actual, after.records, represented valid, ?_⟩
  funext reg index
  rw [RecordLedger.lookup, history, EffectLoopEntry.masked_latest]
  cases effect : effects.record reg with
  | true => simp
  | false =>
      have old := congrFun (congrFun lookup reg) index
      rw [RecordLedger.lookup] at old
      have same := congrFun (keeps.records reg effect) index
      cases found : RecordLedger.latest reg index actual with
      | none => simp
      | some pair => simpa only [effect, Bool.false_eq_true, ite_false, found,
          Option.orElse_some] using! same.trans old

theorem mask_twice (effects : Flags) (summary : Summary) :
    mask effects (mask effects summary) = mask effects summary := by
  induction summary <;> simp_all [mask, EffectRecordFamilies.mask_twice, List.filter_filter]

#verify_clean history_iterations
#verify_clean history_shift
#verify_clean represented
#verify_clean reenter
#verify_clean mask_twice

end FormalRV.Compile.RecursiveRecordMask
