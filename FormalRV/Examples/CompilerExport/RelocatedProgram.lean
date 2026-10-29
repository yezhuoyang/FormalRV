import FormalRV.Compile.Lowering.Scoped.RelocatedSurgerySyntax
import FormalRV.Examples.CompilerExport.ProgramRelocationFixture
import FormalRV.Examples.CompilerExport.OriginAllocationContext

/-! Complete production syntax relocation agrees with Lean on exported symbolic cases.
The saved imported-T/local-Y surgery instantiates the generic protocol theorem for every trip. -/
namespace FormalRV.CompilerExportTests.RelocatedProgram

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open OriginAllocationContext (compiled inside inside_allocated imported compiled_factors)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def testOffsets : ProgramRelocation.Offsets :=
  ⟨.add (.lit 11) (.mul (.var "u") (.lit 3)),
   .add (.lit 23) (.mul (.var "u") (.lit 5)),
   .add (.lit 37) (.mul (.var "u") (.lit 7)),
   .add (.lit 53) (.mul (.var "u") (.lit 11))⟩

theorem exported_offsets : ProgramRelocationFixture.offsets =
    [testOffsets.physical, testOffsets.logical, testOffsets.syndrome, testOffsets.record] := rfl

theorem production_agrees : ∀ sample ∈ ProgramRelocationFixture.samples,
    ProgramRelocation.program testOffsets sample.1 sample.2.1 = sample.2.2 := by decide +kernel

def offsets : ProgramRelocation.Offsets :=
  ⟨.mul (.var "i") (.lit 43), ScopedLoweringParents.offset,
   .mul (.var "i") (.lit 36), .mul (.var "i") (.lit 6)⟩

def temporary : Protocol := SurgeryEmission.emit ScopedLoopParents.code compiled.factors
  "merged2" "LogicDataMerged0" (.lit 0) (.lit 0) (.lit 0)
    (LogicalRelocation.width ScopedLoopParents.code compiled.factors)

def placed : Protocol := ProgramRelocation.protocol offsets 0 temporary

theorem recognized (rest : List Prog) :
    readPrefix ((temporary.instructions ++ rest).map (ProgramRelocation.program offsets 0)) =
      some (placed, rest.map (ProgramRelocation.program offsets 0)) :=
  ProgramRelocation.protocol_read offsets 0 temporary rest

theorem checked (i : Nat) : placed.check ScopedLoopParents.code
    ScopedLoopParentsFixture.target.mergedDecls (ScopedLoweringParents.environment i) = true := by
  apply RelocatedSurgery.checked_scoped compiled offsets 0 1 _ (inside_allocated _) (imported _)
  · decide
  · decide
  · decide
  · rw [compiled_factors]; decide
  · decide
  · change (groundTarget (ScopedLoweringParents.environment i)
      ScopedLoopParents.protocol.target).Pairwise factorsCommute
    rw [RelocatedParents.actual_target]
    simp [groundTarget, groundFactor, factorsCommute, LogicalRelocation.target,
      LogicalRelocation.factor, RelocatedParents.temporary, ScopedParentCount.logical]
  · rw [compiled_factors]
    simp [RelocatedParents.temporary, ScopedParentCount.logical, Environment.eval, nexpr_eval,
      ScopedLoopParents.code, ScopedLoopParentsFixture.target]
  · simp [ScopedLoweringParents.environment]
  · simp [ScopedLoweringParents.environment]
  · simp [ScopedLoweringParents.environment]

theorem saved_operands : placed.target = ScopedLoopParents.protocol.target := rfl

def decoding (env : Environment) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (CheckedExecution.targetContext env)
      (temporary.instructions.map (ProgramRelocation.program offsets 0))
      (.seq (.atom (.measurement env (RelocatedSurgerySyntax.decoded placed))) .skip) :=
  RelocatedSurgerySyntax.relocated_decoding temporary offsets 0 env gadgets fuel 1 [] .skip .nil

theorem incorrect_preparation_refused (i : Nat) :
    ({ placed with preparedData := ⟨.lit 0, .lit 0⟩ } : Protocol).check ScopedLoopParents.code
      ScopedLoopParentsFixture.target.mergedDecls (ScopedLoweringParents.environment i) =
        false := by
  cases h : ({ placed with preparedData := ⟨.lit 0, .lit 0⟩ } : Protocol).check
      ScopedLoopParents.code ScopedLoopParentsFixture.target.mergedDecls
        (ScopedLoweringParents.environment i) with
  | false => rfl
  | true =>
      have valid := (Protocol.check_iff _ _ _ _).mp h
      have prep := valid.2.2.2.2.1
      have endpoint := congrArg (fun b : Band ↦ (ScopedLoweringParents.environment i).eval b.hi)
        prep
      change i * 43 + (0 + 1) = 0 at endpoint
      omega

theorem saved_bands (env : Environment) :
    placed.allocatedData.at env = ScopedLoopParents.protocol.allocatedData.at env ∧
    placed.preparedData.at env = ScopedLoopParents.protocol.preparedData.at env ∧
    placed.allocatedChecks.at env = ScopedLoopParents.protocol.allocatedChecks.at env ∧
    placed.extraction.edst.at env = ScopedLoopParents.protocol.extraction.edst.at env ∧
    placed.extraction.eanc.map (fun b ↦ b.at env) =
      ScopedLoopParents.protocol.extraction.eanc.map (fun b ↦ b.at env) ∧
    placed.merged.mout.at env = ScopedLoopParents.protocol.merged.mout.at env := by
  change (env.eval (.var "i") * 43 + 0, env.eval (.var "i") * 43 + (0 + 1)) = _ ∧ _
  simp [placed, temporary, ProgramRelocation.protocol, ProgramRelocation.merged,
    ProgramRelocation.extraction, ProgramRelocation.band, SurgeryEmission.emit,
    SurgeryEmission.span, offsets, LogicalRelocation.width, compiled_factors,
    RelocatedParents.temporary, ScopedParentCount.logical, ScopedParentCount.count,
    ScopedParentCount.first, ScopedParentCount.origin, Band.at, Environment.eval, nexpr_eval,
    ScopedLoopParents.protocol, ScopedLoopParents.parsed, ScopedLoopParents.body,
    ScopedLoopParents.code, ScopedLoopParentsFixture.target, readPrefix, Prog.spine]

#verify_clean exported_offsets
#verify_clean production_agrees
#verify_clean recognized
#verify_clean checked
#verify_clean saved_operands
#verify_clean decoding
#verify_clean incorrect_preparation_refused
#verify_clean saved_bands

end FormalRV.CompilerExportTests.RelocatedProgram
