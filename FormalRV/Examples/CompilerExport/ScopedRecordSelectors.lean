import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordWrites
import FormalRV.Compile.Lowering.Scoped.ScopedConditional
import FormalRV.Examples.CompilerExport.ScopedLeafParents
import FormalRV.Examples.CompilerExport.RecursiveOrigins
import FormalRV.Examples.CompilerExport.MixedLoopRecords

/-! Actual emitted measurement records acquire their producer origins from accepted lowering.
Controls exercise imported selectors, relocation, guarded uncertainty and a scalar write
that shadows an older retained loop family. No loop family is silently flattened. -/
namespace FormalRV.CompilerExportTests.ScopedRecordSelectors

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band CSel)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def records := ScopedRecordContext.generated ScopedLeafParents.whole.2 ScopedRecordContext.empty

def band : Band := LocalLowering.recordBand ScopedLeafParents.cfg ScopedLeafParents.prepared.after

theorem generated_origin : records.exports = [⟨.scalar ⟨.c, .lit 0, band, true⟩, 1⟩] := rfl

theorem selector : ScopedRecordOrigins.selector .c (.lit 0) records.exports =
    .ok (.bits .cRec band 1) := rfl

theorem relocated (offset : ProgramRelocation.Offsets) :
    ScopedRecordOrigins.selector .c (.lit 0)
      (records.exports.map (ScopedRecordOrigins.move offset.record 0)) =
        .ok (.bits .cRec (ProgramRelocation.band offset.record band) 1) := by
  rw [ScopedRecordOrigins.selector_move, selector]
  rfl

def afterWrite (env : Environment) : ExecutionSimulation.Records :=
  ({} : ExecutionSimulation.Records).bind .c 0 (ExecutionMatch.finalPair env
    (RelocatedSurgerySyntax.decoded RelocatedProgram.placed))

theorem actual_record_context (env : Environment) :
    ScopedRecordContext.Tracks env RelocatedProgram.offsets.record 0 records (afterWrite env) := by
  apply ScopedRecordWrites.measurement ScopedLeafParents.measured
    (ScopedRecordContext.leaf 1 ScopedLeafParents.prepared ScopedRecordContext.empty)
    RelocatedProgram.offsets 0 1 env {} _ (by omega) (by decide)
    RelocatedParents.temporary .c (.lit 0) rfl
  exact RecordFamilies.Tracks.empty env {}

theorem actual_pair (env : Environment) :
    (ProgramRelocation.band RelocatedProgram.offsets.record band).at env =
      ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded RelocatedProgram.placed) :=
  ScopedRecordWrites.final_pair ScopedLeafParents.cfg ScopedLeafParents.prepared.after
    RelocatedParents.temporary RelocatedProgram.offsets 0 env (by decide)

theorem actual_lookup (env : Environment) :
    (afterWrite env).lookup .c 0 =
      some ((ProgramRelocation.band RelocatedProgram.offsets.record band).at env) :=
  ScopedRecordContext.selected env RelocatedProgram.offsets.record 0 records (afterWrite env)
    (actual_record_context env) .c (.lit 0) (band, 1) rfl

def imported : ScopedRecordOrigins.Export := ⟨.scalar MixedLoopRecords.oldM, 0⟩

theorem imported_fixed (offset : ProgramRelocation.Offsets) :
    ScopedRecordOrigins.selector .m (.lit 0)
      ([imported].map (ScopedRecordOrigins.move offset.record 0)) =
        .ok (.bits .cRec MixedLoopRecords.oldM.band 0) := rfl

theorem imported_saved : MixedLoopRecords.oldM.band = MixedLoopRecords.emittedSelector 1 := rfl

def older : ScopedRecordContext.Context RecursiveOrigins.Records.caller.records :=
  ⟨RecursiveOrigins.Records.caller.records.map (⟨·, 0⟩), by
    simp [ScopedRecordOrigins.erase, List.map_map, Function.comp_def]⟩

def finalLeaf :=
  (ScopedLeafEmission.lower MixedLoopRecords.cfg RecursiveOrigins.Records.caller
    RecursiveOrigins.Records.position RecursiveOrigins.Records.finalSource).toOption.get (by rfl)

def finalRecords := ScopedRecordContext.leaf 1 finalLeaf older

theorem family_preserved : finalRecords.exports.drop 1 = older.exports := rfl

theorem newest_scalar : ScopedRecordOrigins.resolve .c (.lit 3) finalRecords.exports =
    .ok (some
      (LocalLowering.recordBand MixedLoopRecords.cfg RecursiveOrigins.Records.position, 1)) :=
  rfl

theorem saved_final (n : Nat) :
    (LocalLowering.recordBand MixedLoopRecords.cfg RecursiveOrigins.Records.position).at
      (MixedLoopRecords.environment n) =
        (MixedLoopRecords.emittedSelector 2).at (MixedLoopRecords.environment n) := by
  rw [(MixedLoopRecords.emitted_pairs n 0).2.2]
  change (4 + n * 2 + 2 - 2, 4 + n * 2 + 2) = (4 + n * 2, 4 + n * 2 + 2)
  congr 1

def uncertain : ScopedRecordOrigins.Export :=
  ⟨.scalar ⟨.m, .lit 0, ⟨.lit 7, .lit 9⟩, false⟩, 1⟩

theorem uncertain_refused (offset : IdxExpr) :
    ScopedRecordOrigins.selector .m (.lit 0)
      ([uncertain, imported].map (ScopedRecordOrigins.move offset 0)) = .error () := by
  rw [show offset =
      (ProgramRelocation.Offsets.mk (.lit 0) (.lit 0) (.lit 0) offset).record from rfl,
    ScopedRecordOrigins.selector_move]
  rfl

def finalGuard : QParamPPMAST := match MixedLoopRecordsFixture.source.progBody with
  | some (.app _ (.app _ (.app _ (.app _ (.app _ (.app _ guard)))))) => guard
  | _ => .nop

def destination : CSite := match finalGuard with
  | .cond site _ => site
  | _ => ⟨.lit 0, .c⟩

def frameSource : List PFactorS := match finalGuard with
  | .cond _ (.frameP factors) => factors
  | _ => []

theorem final_guard_shape : finalGuard = .cond ⟨.lit 3, .c⟩ (.frameP [⟨.lit 0, .x, .q⟩]) := rfl

def consumer := (ScopedConditional.lower MixedLoopRecords.cfg (finalLeaf.bindings 1).ports
  finalRecords.exports destination frameSource).toOption.get (by rfl)

theorem consumer_origin : consumer.pair.2 = 1 := rfl

theorem consumer_saved (n : Nat) : consumer.pair.1.at (MixedLoopRecords.environment n) =
    (MixedLoopRecords.emittedSelector 2).at (MixedLoopRecords.environment n) := saved_final n

theorem consumer_relocated (offset : ProgramRelocation.Offsets) :
    (consumer.move offset 0).instruction =
      ProgramRelocation.statement offset 0 consumer.instruction :=
  consumer.instruction_move offset 0

def consumer_decoding (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (CheckedExecution.targetContext env)
      [.stmt (ProgramRelocation.statement offset 0 consumer.instruction)]
      (.seq (.atom ((consumer.move offset 0).action env)) .skip) := by
  rw [← consumer.instruction_move offset 0]
  exact (consumer.move offset 0).decoding env gadgets fuel 1 [] .skip .nil

def unscopedConsumer := (ScopedLeafEmission.lower MixedLoopRecords.cfg (finalLeaf.bindings 1)
  finalLeaf.after finalGuard).toOption.get (by rfl)

theorem unscopedConsumer_origin : unscopedConsumer.instructions =
    [.stmt (.condFrame [.bits .cRec consumer.pair.1 0] consumer.target)] := rfl

theorem misplaced_pair (n : Nat) :
    (CheckedExecution.targetContext (MixedLoopRecords.environment n)).selector
      (ProgramRelocation.selector ⟨.lit 0, .lit 0, .lit 0, .lit 7⟩ 0
        (.bits .cRec consumer.pair.1 0)) = .ok (4 + n * 2, 4 + n * 2 + 2) ∧
    (consumer.move ⟨.lit 0, .lit 0, .lit 0, .lit 7⟩ 0).pair.1.at
      (MixedLoopRecords.environment n) = (7 + (4 + n * 2), 7 + (4 + n * 2 + 2)) := by
  change Except.ok (0 + (4 + n * 2 + 2 - 2), 0 + (4 + n * 2 + 2)) = _ ∧
    (7 + (4 + n * 2 + 2 - 2), 7 + (4 + n * 2 + 2)) = _
  simp

#verify_clean generated_origin
#verify_clean selector
#verify_clean relocated
#verify_clean actual_record_context
#verify_clean actual_pair
#verify_clean actual_lookup
#verify_clean imported_fixed
#verify_clean imported_saved
#verify_clean older
#verify_clean family_preserved
#verify_clean newest_scalar
#verify_clean saved_final
#verify_clean uncertain_refused
#verify_clean consumer_origin
#verify_clean final_guard_shape
#verify_clean consumer_saved
#verify_clean consumer_relocated
#verify_clean consumer_decoding
#verify_clean unscopedConsumer_origin
#verify_clean misplaced_pair

end FormalRV.CompilerExportTests.ScopedRecordSelectors
