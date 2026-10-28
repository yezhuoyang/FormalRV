import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramFraming
import FormalRV.Compile.Lowering.RecordCompiler.SymbolicCallEntry
import FormalRV.Examples.CompilerExport.GeneratedScopedProgram
import FormalRV.Examples.CompilerExport.ScopedRecursiveChoices

/-! Actual parsed loop/choice continuations and nested choices exercise generic framing.
Replay transport preserves the very same final cursors; no iteration histories are assumed. -/
namespace FormalRV.CompilerExportTests.GeneratedProgramFraming

open FormalRV.Compile
open TranslationValidation (Environment)
open GeneratedScopedProgram (compiled source)
open ScopedEffectReentry (cfg)
open ScopedEffectIterations (offset)
open LoopChoiceContinuationFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem local_checked : ScopedProgramFraming.check compiled.2 = true := by decide +kernel

theorem names (serial : Nat) : cfg.dataFamily ++ "Merged" ++ toString serial ≠
    "LogicalAncilla" := (ScopedLoopExit.initial_floors 0).names serial

noncomputable def framed (env : Environment) :=
  ScopedProgramFraming.construct compiled.2 local_checked names env target.gadgets 0

theorem relocated :
    (ScopedProgramFraming.relative compiled.2).map (ProgramRelocation.program offset 0) =
      compiled.1.instructions := ScopedProgramFraming.relocated compiled.2

theorem independently_decoded (env : Environment) :
    (TargetDerivationProducer.certify target.gadgets compiled.2.budget 0
      (CallAtomicCorrespondence.context env offset)
      (ScopedProgramFraming.relative compiled.2)).isSome = true :=
  TargetDerivationComplete.accepted (framed env).decoding

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
      (framed (ScopedLoopExit.environment n)).tree).isSome = true := by
  obtain ⟨_, replay, _⟩ := GeneratedScopedProgram.replay (ScopedLoopExit.environment n) [{}]
    (by simp) (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (ScopedLoopExit.initial_names n) fuel
  exact (TargetReplayTransport.replay replay (framed _).compatible).accepted (by simp)

theorem choices_local (which : ScopedRecursiveChoices.Variant) :
    ScopedRecursiveFraming.check SymbolicCallEntry.offsets 0
      (ScopedRecursiveChoices.compiled which).2 = true := by
  cases which <;> decide +kernel

noncomputable def choiceFramed (which : ScopedRecursiveChoices.Variant) (env : Environment) :=
  ScopedRecursiveFraming.construct (ScopedRecursiveChoices.compiled which).2
    SymbolicCallEntry.offsets (choices_local which)
    (ScopedRecursiveChoices.floors {} SymbolicCallEntry.offsets).names env
    (ScopedRecursiveChoices.targetFile which).gadgets 0
    (ScopedRecursiveChoices.targetFile which).mergedDecls

theorem choices_decoded (which : ScopedRecursiveChoices.Variant) (env : Environment) :
    (TargetDerivationProducer.certify (ScopedRecursiveChoices.targetFile which).gadgets
      (ScopedRecursiveChoices.compiled which).2.budget 0
      (CallAtomicCorrespondence.context env SymbolicCallEntry.offsets)
      (ScopedRecursiveChoices.compiled which).1.instructions).isSome = true :=
  TargetDerivationComplete.accepted (choiceFramed which env).decoding

theorem choices_certified (which : ScopedRecursiveChoices.Variant) (env : Environment)
    (fuel : Nat) (fresh : FormalRV.Compile.ChoiceSpine.Fresh env) :
    (SparseReplay.certifyAll ScopedRecursiveChoices.cfg.code
      (ScopedRecursiveChoices.targetFile which).mergedDecls
      [ScopedCursorSequence.input (ScopedSequenceCorrect.environment env) SymbolicCallEntry.offsets]
      (SourceExecution.expand (ScopedRecursiveChoices.sourceFile which).gadgets fuel
        (ScopedCursorSequence.context (ScopedSequenceCorrect.environment env))
        (ScopedRecursiveChoices.source which))
      (choiceFramed which (ScopedSequenceCorrect.environment env)).tree).isSome = true := by
  obtain ⟨_, replay, _⟩ := ScopedRecursiveChoices.constructed which env SymbolicCallEntry.offsets
    fuel fresh
  exact (TargetReplayTransport.replay replay (choiceFramed which _).compatible).accepted (by simp)

#verify_clean local_checked
#verify_clean names
#verify_clean relocated
#verify_clean independently_decoded
#verify_clean certified_from_empty
#verify_clean choices_local
#verify_clean choices_decoded
#verify_clean choices_certified

end FormalRV.CompilerExportTests.GeneratedProgramFraming
