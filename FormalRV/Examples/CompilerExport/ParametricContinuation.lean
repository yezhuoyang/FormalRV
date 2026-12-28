import FormalRV.Compile.Target.TargetContinuation
import FormalRV.Compile.FileCertificate.PhysicalActionRequirements
import FormalRV.Examples.CompilerExport.ParametricCallQuantum

/-! Actual OCaml output for a gadget-call loop followed by a frame instruction.
Continuation composition retains the loop and its calls at every trip count and exponent. -/
namespace FormalRV.CompilerExportTests.ParametricContinuation

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Stmt Prog)
open TranslationValidation AddressedPauliMatrix
open ParametricRotationCertificate (code environment cursor inventory place mapping)

def source := ParametricRotationContinuation.source
def target := ParametricRotationContinuation.target

def instruction : Stmt := .frame [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩]
def factors : List GroundFactor := [("LogicData", 0, 0, .z)]
def suffix : GuardedTargetExecution.Action := .seq (.atom (.frame factors)) .skip
def tree (count exponent : Nat) :=
  TargetContinuation.attach (ParametricCallComposition.tree count exponent) suffix

theorem source_shape : source.progBody.getD .nop =
    .app (ParametricCallComposition.source.progBody.getD .nop) (.frameP [⟨.lit 0, .z, .q⟩]) := rfl

theorem target_shape : target.body.spine =
    ParametricCallComposition.target.body.spine ++ [.stmt instruction] := rfl

def suffix_derivation (count exponent : Nat) : TargetComposition.Derivation target.gadgets 2 8
    (CheckedExecution.targetContext (environment count exponent)) [.stmt instruction] suffix := by
  apply TargetComposition.Derivation.primitive (.frame _) ?_ .nil
  simp [instruction, suffix, factors, GuardedTargetExecution.atomic, TargetExecution.expand,
    readPrefix, CheckedExecution.targetContext, environment, Environment.eval,
    nexpr_eval, TargetExecution.Context.target,
    ValidationTraversal.CallFrame.target, ValidationTraversal.CallFrame.factor,
    groundTarget, groundFactor]
  rfl

noncomputable def target_derivation (count exponent : Nat) :
    TargetComposition.Derivation target.gadgets 258 8
      (CheckedExecution.targetContext (environment count exponent)) target.body.spine
      (tree count exponent) := by
  rw [target_shape]
  exact TargetContinuation.append (ParametricCallComposition.targetDerivation count exponent)
    (suffix_derivation count exponent)

noncomputable def source_derivation (count exponent : Nat) :
    SourceComposition.Derivation code target.mergedDecls source.gadgets 8
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)
      [cursor count exponent] (DynamicPreparationMatch.spine (tree count exponent))
      [cursor count exponent] := by
  rw [source_shape]
  apply TargetContinuation.source_sequence
    (ParametricCallComposition.sourceDerivation count exponent)
  apply SourceComposition.Derivation.leaf (by trivial)
  apply List.Forall₂.cons ?_ .nil
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.frame
  simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, factors, cursor,
    GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
    CheckedExecution.addressing, CheckedExecution.sourceContext, environment,
    Instrument.Context.site, Instrument.Context.index, ParametricRotationCertificate.code,
    ParametricRotationLoop.target, nexpr_eval, Except.toOption]

theorem target_expanded (count exponent : Nat) :
    GuardedTargetExecution.expand target.gadgets 258 8
      (CheckedExecution.targetContext (environment count exponent)) target.body.spine =
        .ok (tree count exponent) := (target_derivation count exponent).expands

theorem atoms (count exponent : Nat) : GuardedTargetExecution.atoms (tree count exponent) =
    GuardedTargetExecution.atoms (ParametricRotationCertificate.tree count exponent) ++
      [.frame factors] := by
  rw [tree, TargetContinuation.atoms_attach, ParametricCallComposition.same_atoms]
  rfl

#verify_clean source_shape
#verify_clean target_shape
#verify_clean suffix_derivation
#verify_clean target_derivation
#verify_clean source_derivation
#verify_clean target_expanded
#verify_clean atoms

end FormalRV.CompilerExportTests.ParametricContinuation
