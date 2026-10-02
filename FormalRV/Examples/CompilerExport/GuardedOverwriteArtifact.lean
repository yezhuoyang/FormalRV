import FormalRV.Examples.CompilerExport.ArtifactGuardedRead
import FormalRV.Examples.CompilerExport.GuardedOverwriteControls

/-! Exact raw-file association for the branch-dependent guarded overwrite instrument. -/
namespace FormalRV.CompilerArtifactTests.GuardedOverwriteArtifact

open FormalRV.Compile FormalRV.QParamPPM
open GuardedOverwriteModel

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem parsed_source : Parsed.GuardedOverwrite.source = GuardedOverwrite.source := rfl

theorem parsed_code : Parsed.GuardedOverwrite.target.codes = [code] := rfl

/-- Reassociation of printed sequential statements changes the AST, but independent execution
recovers exactly the same retained guard and full merge/extract/decode/split protocol. -/
theorem parsed_expanded :
    GuardedTargetExecution.expand Parsed.GuardedOverwrite.target.gadgets 128 8
      (CheckedExecution.targetContext {}) Parsed.GuardedOverwrite.target.body.spine =
        .ok tree := rfl

theorem parsed_execution (state : TargetExecution.State Density) :
    GuardedTargetExecution.denote physicalLeaf Parsed.GuardedOverwrite.target.gadgets 128 8
      (CheckedExecution.targetContext {}) Parsed.GuardedOverwrite.target.body state =
    GuardedTargetExecution.denote physicalLeaf GuardedOverwrite.target.gadgets 128 8
      (CheckedExecution.targetContext {}) GuardedOverwrite.target.body state := by
  simp only [GuardedTargetExecution.denote, parsed_expanded, expanded]

/-- Actual file bytes, independently parsed on both sides, implement the canonical source
instrument for every logical input. The decoder follows each output branch's active binding.
Rank, signs, initial encoding and branch weights have no additional caller-supplied premises. -/
theorem raw_guarded_overwrite_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    PreparationRebindControls.initialEncoding.matrix.conjTranspose *
      PreparationRebindControls.initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ (source : FormalRV.QParamQEC.Syntax.SourceFile)
      (target : FormalRV.QParamQEC.Syntax.File) (outputs : List State),
      ArtifactRead.source GuardedRead.sourceBytes = some source ∧
      ArtifactRead.target GuardedRead.targetBytes = some target ∧
      target.codes = [code] ∧
      GuardedTargetExecution.denote physicalLeaf target.gadgets 128 8
        (CheckedExecution.targetContext {}) target.body
        ⟨EncodingIsometry.encodeDensity PreparationRebindControls.initialEncoding.matrix ρ, outcomes⟩ =
          .ok (outputs.map GuardedObservation.State.physical) ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets
        8 ctx (source.progBody.getD .nop) ⟨ρ, initial⟩ =
          .ok (outputs.map (GuardedObservation.observe observations initial)) ∧
      (∀ next ∈ outputs, finished next) ∧
      (∀ next ∈ outputs, next.cursor.reserved = 2) ∧
      (∀ next ∈ outputs, Matrix.trace (GuardedObservation.observe observations initial next).quantum =
        Matrix.trace next.physical.quantum) := by
  obtain ⟨hi, hr, hsign, outputs, ht, hs, hf, hreserved, hweight⟩ :=
    GuardedOverwriteControls.actual_encoded_guarded_overwrite_correct initial outcomes ρ
  refine ⟨hi, hr, hsign, Parsed.GuardedOverwrite.source, Parsed.GuardedOverwrite.target, outputs,
    GuardedRead.source_read, GuardedRead.target_read, parsed_code, ?_, ?_, hf, hreserved, hweight⟩
  · rw [parsed_execution]
    exact ht
  · rw [parsed_source]
    exact hs

#verify_clean parsed_source
#verify_clean parsed_code
#verify_clean parsed_expanded
#verify_clean parsed_execution
#verify_clean raw_guarded_overwrite_correct

end FormalRV.CompilerArtifactTests.GuardedOverwriteArtifact
