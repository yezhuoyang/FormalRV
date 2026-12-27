import FormalRV.Compile.Source.SourceDerivationProducer
import FormalRV.Compile.Target.TargetDerivationProducer
import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Compile.Lowering.Resources.ReservationProducer

/-!
# One construction recovering source and target derivations

One construction (`certify`, `Certificate`, `certifyAllocated`) recovers both composition derivations from
the source and emitted file. The target is decoded first; the source walk then computes call-return
cursors, loop paths and guard joins against exactly that decoded tree (`Certificate.replay`,
`Certificate.executed`, `Certificate.reservations`, `Certificate.replayAccepted`). No intermediate history or
derivation is an argument. This checks structural correspondence; code, physical layout and resource
validation remain the responsibilities of the existing whole-file quantum certificate.
-/

namespace FormalRV.Compile.ConstructedTraversal

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File CodeBlock)
open TranslationValidation (Environment)

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (fuel budget : Nat) where
  code : CodeBlock
  codeDeclared : target.codes = [code]
  program : QParamPPMAST
  sourceBody : source.progBody = some program
  emitted : TargetDerivationProducer.Certificate target.gadgets budget fuel
    (CheckedExecution.targetContext environment) target.body.spine
  sourceReceipt : SourceDerivationProducer.Certificate code target.mergedDecls source.gadgets
    fuel (CheckedExecution.sourceContext environment) program
    [DynamicFileStructure.initialCursor environment] emitted.tree

def certify (source : SourceFile) (target : File) (environment : Environment)
    (fuel budget : Nat) : Option (Certificate source target environment fuel budget) := do
  match declared : target.codes with
  | [code] =>
      match found : source.progBody with
      | none => none
      | some program => do
          let emitted ← TargetDerivationProducer.certify target.gadgets budget fuel
            (CheckedExecution.targetContext environment) target.body.spine
          let receipt ← SourceDerivationProducer.certifyAll code target.mergedDecls source.gadgets
            fuel (CheckedExecution.sourceContext environment) program
            [DynamicFileStructure.initialCursor environment] emitted.tree
          return ⟨code, declared, program, found, emitted, receipt⟩
  | _ => none

noncomputable def Certificate.replay (result : Certificate source target environment fuel budget) :
    DynamicReplayProducer.Certificate result.code target.mergedDecls
      [DynamicFileStructure.initialCursor environment]
      (SourceExecution.expand source.gadgets fuel
        (CheckedExecution.sourceContext environment) result.program) result.emitted.tree :=
  ⟨result.sourceReceipt.after, result.sourceReceipt.derivation.plan⟩

theorem Certificate.executed (result : Certificate source target environment fuel budget)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P) :
    GuardedTargetExecution.denote leaf target.gadgets budget fuel
      (CheckedExecution.targetContext environment) target.body state.physical =
        .ok ((result.replay.plan.run leaf state).map GuardedObservation.State.physical) := by
  rw [GuardedTargetExecution.denote, result.emitted.expands]
  exact congrArg Except.ok (result.replay.erases leaf state).symm

theorem Certificate.reservations (result : Certificate source target environment fuel budget)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P)
    (initial : state.cursor = DynamicFileStructure.initialCursor environment) :
    ∀ next ∈ result.replay.plan.run leaf state,
      next.cursor.reserved = GuardedExecutionSimulation.reservations result.emitted.tree := by
  simpa only [DynamicFileStructure.initialCursor, Nat.zero_add] using!
    result.replay.reservations leaf state initial

/-- The existing replay producer accepts the computed source traversal. Its successful
output is a conclusion, not an additional check required of the caller. -/
theorem Certificate.replayAccepted (result : Certificate source target environment fuel budget) :
    (DynamicReplayProducer.certifyAll result.code target.mergedDecls
      [DynamicFileStructure.initialCursor environment]
      (SourceExecution.expand source.gadgets fuel
        (CheckedExecution.sourceContext environment) result.program) result.emitted.tree).isSome =
        true :=
  DynamicReplayProducer.certifyAll_complete result.sourceReceipt.derivation.plan (by simp)

/-- Source histories and monotone allocation windows are both generated from the files. -/
structure Allocated (source : SourceFile) (target : File) (environment : Environment)
    (fuel budget : Nat) (start : ReservationTraversal.Bases) where
  traversal : Certificate source target environment fuel budget
  resources : ReservationProducer.Certificate start traversal.emitted.tree

def certifyAllocated (source : SourceFile) (target : File) (environment : Environment)
    (fuel budget : Nat) (start : ReservationTraversal.Bases) :
    Option (Allocated source target environment fuel budget start) := do
  let traversal ← certify source target environment fuel budget
  let resources ← ReservationProducer.certify start traversal.emitted.tree
  return ⟨traversal, resources⟩

#verify_clean certifyAllocated
#verify_clean certify
#verify_clean Certificate.replay
#verify_clean Certificate.executed
#verify_clean Certificate.reservations
#verify_clean Certificate.replayAccepted

end FormalRV.Compile.ConstructedTraversal
