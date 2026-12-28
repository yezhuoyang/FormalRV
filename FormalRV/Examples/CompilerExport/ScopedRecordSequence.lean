import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceSyntax
import FormalRV.Examples.CompilerExport.ScopedRecordSelectors

/-! The actual saved final measurement and conditional are compiled together. Selector
origins and output record histories come from the sequence compiler, including relocation. -/
namespace FormalRV.CompilerExportTests.ScopedRecordSequence

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open FormalRV.QParamQEC.Syntax (Gadget)
open ScopedRecordSelectors (finalLeaf consumer older)

def source : QParamPPMAST := match MixedLoopRecordsFixture.source.progBody with
  | some (.app _ (.app _ (.app _ (.app _ (.app _ tail))))) => tail
  | _ => .nop

theorem actual_source : source =
    .app RecursiveOrigins.Records.finalSource ScopedRecordSelectors.finalGuard := rfl

def before : ScopedSequenceRecords.State :=
  ⟨⟨RecursiveOrigins.Records.caller, RecursiveOrigins.Records.position⟩, older⟩

def compiled :=
  (ScopedSequenceRecords.lower MixedLoopRecords.cfg 1 before source).toOption.get (by rfl)

theorem generated_context : compiled.1.after.records.exports =
    ScopedRecordSelectors.finalRecords.exports := rfl

theorem generated_instructions : compiled.1.instructions =
    finalLeaf.instructions ++ [.stmt consumer.instruction] := rfl

theorem generated_selector : ScopedRecordOrigins.selector .c (.lit 3)
    compiled.1.after.records.exports = .ok (.bits .cRec consumer.pair.1 1) := rfl

theorem complete_decoding (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    GuardedTargetExecution.expand gadgets compiled.2.budget fuel
      (CheckedExecution.targetContext env)
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 env) := compiled.2.expands offset 0 env gadgets fuel

theorem sufficient_fuel (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (budget fuel : Nat) (enough : 4 ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 env) :=
  compiled.2.sufficient offset 0 env gadgets budget fuel enough

theorem generated_history (offset : ProgramRelocation.Offsets) (env : Environment)
    (records : ExecutionSimulation.Records)
    (initial : ScopedRecordContext.Tracks env offset.record 0 before.records records) :
    ScopedRecordContext.Tracks env offset.record 0 compiled.1.after.records
      (compiled.2.executeRecords offset 0 env records) :=
  compiled.2.tracked offset 0 env records initial (by decide) (by decide)

theorem actual_selector_lookup (offset : ProgramRelocation.Offsets) (env : Environment)
    (records : ExecutionSimulation.Records)
    (initial : ScopedRecordContext.Tracks env offset.record 0 before.records records) :
    (compiled.2.executeRecords offset 0 env records).lookup .c 3 =
      some ((consumer.move offset 0).pair.1.at env) := by
  apply ScopedRecordContext.selected env offset.record 0 compiled.1.after.records
    (compiled.2.executeRecords offset 0 env records) (generated_history offset env records initial)
    .c (.lit 3) consumer.pair
  rfl

theorem imported_family_survives : compiled.1.after.records.exports.drop 1 = older.exports := rfl

theorem unscopedConsumer_excluded :
    ¬ ScopedSequenceRecords.Plain ScopedRecordSelectors.unscopedConsumer.op := by
  exact id

def parentsBefore : ScopedSequenceRecords.State :=
  ⟨ScopedLeafParents.initial, ScopedRecordContext.empty⟩

def parents := (ScopedSequenceRecords.lower ScopedLeafParents.cfg 1 parentsBefore
  ScopedLeafParents.body).toOption.get (by rfl)

theorem parents_instructions :
    parents.1.instructions = ScopedLeafParents.whole.1.instructions := rfl

theorem parents_decoding (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    GuardedTargetExecution.expand gadgets parents.2.budget fuel
      (CheckedExecution.targetContext env)
      (parents.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (parents.2.tree offset 0 env) := parents.2.expands offset 0 env gadgets fuel

#verify_clean actual_source
#verify_clean generated_context
#verify_clean generated_instructions
#verify_clean generated_selector
#verify_clean complete_decoding
#verify_clean sufficient_fuel
#verify_clean generated_history
#verify_clean actual_selector_lookup
#verify_clean imported_family_survives
#verify_clean unscopedConsumer_excluded
#verify_clean parents_instructions
#verify_clean parents_decoding

end FormalRV.CompilerExportTests.ScopedRecordSequence
