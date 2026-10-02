import FormalRV.Examples.CompilerExport.GeneralCodeCompleteness

/-! The actual non-CSS source/target pair preserves the complete canonical quantum instrument. -/
namespace FormalRV.CompilerArtifactTests.GeneralCodeQuantum

open FormalRV.Compile FormalRV.QParamPPM
open GeneralCodeEncoding
open EncodingIsometry ExecutionObservation
open ExecutionSimulation (observe)
open scoped Matrix

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def instructions : List TargetExecution.Action :=
  (TargetExecution.expand GeneralCode.target.gadgets 128 8 (CheckedExecution.targetContext {})
    GeneralCode.target.body.spine).toOption.getD []

def execution : CheckedExecution.Certificate GeneralCode.source GeneralCode.target {}
    5 place inventory 16 8 128 where
  code := code
  codeDeclared := by decide
  body := sourceBody
  sourceBody := rfl
  shape := by decide +kernel
  instructions := instructions
  expanded := rfl
  matched := by decide +kernel
  operators := by decide +kernel

theorem parsed_execution (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (AddressedPauliMatrix.Density 5)) (state) :
    TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 5 place) code delivery)
      Parsed.GeneralCode.target.gadgets 128 8 (CheckedExecution.targetContext {})
      Parsed.GeneralCode.target.body state =
    TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 5 place) code delivery)
      GeneralCode.target.gadgets 128 8 (CheckedExecution.targetContext {})
      GeneralCode.target.body state := rfl

/-- Arbitrary logical input, exact physical output branches, canonical source records and all
record-event weights. The entire original target program is interpreted, including extraction,
decode, split and feed-forward. No matrix or channel equality is assumed by the caller. -/
theorem actual_quantum_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (AddressedPauliMatrix.Density 5))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    E.conjTranspose * E = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ after logicalOutputs physicalOutputs,
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model 5 place) code delivery)
          GeneralCode.target.gadgets 128 8 (CheckedExecution.targetContext {})
          GeneralCode.target.body ⟨encodeDensity E ρ, outcomes⟩ = .ok physicalOutputs ∧
      Instrument.eval (CanonicalSourceExecution.sourceLeaf 1 1) GeneralCode.source.gadgets
          8 (CheckedExecution.sourceContext {}) sourceBody ⟨ρ, initial⟩ = .ok logicalOutputs ∧
      (physicalOutputs.map (observe after initial)).map (decodeState E) = logicalOutputs ∧
      (∀ event, eventWeight event (physicalOutputs.map (observe after initial)) =
        eventWeight event logicalOutputs) := by
  obtain ⟨after, logicalOutputs, physicalOutputs, ht, hs, heq, _⟩ :=
    EncodedExecution.checked_correct_with_matrix execution logical E codespace source_compatible
      initial delivery ρ outcomes
  have hc := CanonicalSourceExecution.eval_correct code (CheckedExecution.addressing {})
    numbering 1 GeneralCode.source.gadgets 8 (CheckedExecution.sourceContext {})
    sourceBody source_canonical
  change Instrument.eval
    (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel numbering) code
      (CheckedExecution.addressing {})) GeneralCode.source.gadgets 8
    (CheckedExecution.sourceContext {}) sourceBody ⟨ρ, initial⟩ = .ok logicalOutputs at hs
  rw [hc] at hs
  refine ⟨encoder.isometry, GeneralCodeControls.fiveQubitCertificate.rank_correct,
    GeneralCodeControls.fiveQubitCertificate.signed_consistent,
    after, logicalOutputs, physicalOutputs, ht, hs, ?_, ?_⟩
  · exact decode_branches E encoder.isometry _ _ heq
  · exact eventWeight_branches E encoder.isometry _ _ heq

/-- Both exact files are independently parsed. The theorem observes the actual parsed QEC
program and the canonical interpretation of the parsed source, not merely a re-rendered AST. -/
theorem raw_quantum_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (AddressedPauliMatrix.Density 5))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (source : FormalRV.QParamQEC.Syntax.SourceFile) (target : FormalRV.QParamQEC.Syntax.File),
    ∃ after logicalOutputs physicalOutputs,
      ArtifactRead.source GeneralCodeControls.sourceBytes = some source ∧
      ArtifactRead.target GeneralCodeControls.targetBytes = some target ∧
      source.codes = [code] ∧ target.codes = [code] ∧
      E.conjTranspose * E = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
      CodeRankCertificate.SignedConsistent code ∧
      (∀ v : Fin 32 → ℂ,
        (∃ logical, E *ᵥ logical = v) ↔ EncodingCompleteness.Codespace code v) ∧
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model 5 place) code delivery)
          target.gadgets 128 8 (CheckedExecution.targetContext {}) target.body
          ⟨encodeDensity E ρ, outcomes⟩ = .ok physicalOutputs ∧
      Instrument.eval (CanonicalSourceExecution.sourceLeaf 1 1) source.gadgets
          8 (CheckedExecution.sourceContext {}) (source.progBody.getD .nop) ⟨ρ, initial⟩ =
            .ok logicalOutputs ∧
      (physicalOutputs.map (observe after initial)).map (decodeState E) = logicalOutputs ∧
      (∀ event, eventWeight event (physicalOutputs.map (observe after initial)) =
        eventWeight event logicalOutputs) := by
  obtain ⟨hi, hr, hsign, after, logicalOutputs, physicalOutputs, ht, hs, hd, hw⟩ :=
    actual_quantum_correct initial outcomes delivery ρ
  refine ⟨Parsed.GeneralCode.source, Parsed.GeneralCode.target, after,
    logicalOutputs, physicalOutputs,
    GeneralCodeControls.source_read, GeneralCodeControls.target_read,
    by decide, by decide, hi, hr, hsign, GeneralCodeCompleteness.full_codespace, ?_, ?_, hd, hw⟩
  · rw [parsed_execution]
    exact ht
  · rw [GeneralCodeControls.parsed_source_is_exported]
    exact hs

#verify_clean execution
#verify_clean parsed_execution
#verify_clean actual_quantum_correct
#verify_clean raw_quantum_correct

end FormalRV.CompilerArtifactTests.GeneralCodeQuantum
