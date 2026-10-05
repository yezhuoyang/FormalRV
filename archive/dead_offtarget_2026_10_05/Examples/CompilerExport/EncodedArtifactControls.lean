import FormalRV.Examples.CompilerExport.ArtifactExportReceipt
import FormalRV.Compile.FileCertificate.ArtifactCertification

namespace FormalRV.CompilerArtifactTests.EncodedControls

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe Valid)
open EncodingIsometry (encodeDensity)
open ArtifactText

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem source_metadata_checked : ArtifactMetadata.sourceFile Encoded.source = true :=
  DecodedControls.source_metadata
/-- A receipt produced by the public checker for the exact byte-loaded artifacts. -/
noncomputable def receipt : EncodedArtifact.Certificate sourceBytes targetBytes Encoded.source
    Encoded.target environment 1 1 place inventory 16 8 32 where
  sourceSurface := ArtifactSurface.checkSource_sound _ _ source_surface_checked
  targetSurface := ArtifactSurface.checkTarget_sound _ _ target_surface_checked
  sourceNames := source_metadata_checked
  targetMetadata := metadata_checked
  encoded := encoded

private theorem produced :
    EncodedArtifact.certify sourceBytes targetBytes Encoded.source Encoded.target environment
      1 1 place inventory rankProducer identityEncoding 16 8 32 = .ok receipt :=
  ArtifactCertification.encoded_certify receipt rankProducer producer_supplies_rank

theorem complete_encoded_artifact_accepted : accepted sourceBytes targetBytes = true := by
  exact ArtifactCertification.encoded_check receipt rankProducer producer_supplies_rank
def collapsedEncoding : ExecutionEncoding.Witness 1 1 :=
  { identityEncoding with address := fun _ ↦ 0 }
def outOfBoundsEncoding : ExecutionEncoding.Witness 1 1 :=
  { identityEncoding with logicalBase := fun _ ↦ 1 }

private theorem encoder_refusal
    (c : EncodedArtifact.Certificate s t source target env pw lw pos inv lb cf sb)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.encoded.ranked.execution.code = some c.encoded.ranked.rank.witness)
    (w : ExecutionEncoding.Witness pw lw)
    (hf : ExecutionEncoding.check c.encoded.ranked.execution.code pos inv
      (CheckedExecution.addressing env)
      (SourceExecution.expand source.gadgets cf (CheckedExecution.sourceContext env)
        c.encoded.ranked.execution.body) w = false) :
    EncodedArtifact.check s t source target env pw lw pos inv producer w lb cf sb = false := by
  simp only [EncodedArtifact.check, EncodedArtifact.certify,
    ArtifactCertification.source_complete c.sourceSurface,
    ArtifactCertification.target_complete c.targetSurface, c.sourceNames, c.targetMetadata,
    dite_true, EncodedExecution.certify,
    ExecutionCertification.ranked_certify c.encoded.ranked producer hp,
    bind, Except.bind, hf, Bool.false_eq_true, dite_false]

theorem collapsed_encoder_refused : accepted sourceBytes targetBytes collapsedEncoding = false := by
  exact encoder_refusal receipt rankProducer producer_supplies_rank collapsedEncoding (by rfl)

theorem wrong_logical_address_refused : accepted sourceBytes targetBytes outOfBoundsEncoding = false := by
  exact encoder_refusal receipt rankProducer producer_supplies_rank outOfBoundsEncoding (by rfl)

private theorem source_surface_refusal
    (c : EncodedArtifact.Certificate s t source target env pw lw pos inv lb cf sb)
    (producer : RankedExecution.WitnessProducer) (s' : String)
    (hf : ArtifactSurface.checkSource s' source = false) :
    EncodedArtifact.check s' t source target env pw lw pos inv producer
      c.encoded.encoding.witness lb cf sb = false := by
  simp only [EncodedArtifact.check, EncodedArtifact.certify, hf, Bool.false_eq_true, dite_false]

private theorem target_surface_refusal
    (c : EncodedArtifact.Certificate s t source target env pw lw pos inv lb cf sb)
    (producer : RankedExecution.WitnessProducer) (t' : String)
    (hf : ArtifactSurface.checkTarget t' target = false) :
    EncodedArtifact.check s t' source target env pw lw pos inv producer
      c.encoded.encoding.witness lb cf sb = false := by
  simp only [EncodedArtifact.check, EncodedArtifact.certify,
    ArtifactCertification.source_complete c.sourceSurface, dite_true,
    hf, Bool.false_eq_true, dite_false]

theorem source_operator_mutation_refused :
    accepted (ArtifactSurface.replaceText sourceBytes "frame X data[0]" "frame Z data[0]") targetBytes = false := by
  apply source_surface_refusal receipt rankProducer
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta sourceBytes
  simp only [String.toList_ofList, String.toList_append]
  rfl
theorem target_preparation_mutation_refused :
    accepted sourceBytes (ArtifactSurface.replaceText targetBytes "prepare |+>" "prepare |0>") = false := by
  apply target_surface_refusal receipt rankProducer
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta targetBytes
  simp only [String.toList_ofList, String.toList_append]
  rfl

/-- Every source-visible branch and record agrees for arbitrary logical input. The same receipt
proves isometry, the actual declared rank and consistent stabilizer signs. -/
theorem actual_encoded_artifacts_correct
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density 1))
    (ρ : Density 1) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactSurface.sourceLines Encoded.source = some (ArtifactSurface.significantLines sourceBytes) ∧
    ArtifactSurface.significantLines targetBytes = ArtifactSurface.targetLines Encoded.target ∧
    receipt.encoded.encoding.matrix.conjTranspose * receipt.encoded.encoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan receipt.encoded.ranked.execution.code) +
      receipt.encoded.ranked.execution.code.k = receipt.encoded.ranked.execution.code.n ∧
    CodeRankCertificate.SignedConsistent receipt.encoded.ranked.execution.code ∧
    ∃ after logicalOutputs physicalOutputs,
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model 1 place)
            receipt.encoded.ranked.execution.code delivery)
          Encoded.target.gadgets 32 8 (CheckedExecution.targetContext environment) Encoded.target.body
          { quantum := encodeDensity receipt.encoded.encoding.matrix ρ, outcomes := outcomes } =
        .ok physicalOutputs ∧
      Instrument.eval
          (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel receipt.encoded.encoding.witness)
            receipt.encoded.ranked.execution.code (CheckedExecution.addressing environment))
          Encoded.source.gadgets 8 (CheckedExecution.sourceContext environment)
          receipt.encoded.ranked.execution.body (observe {} initial { quantum := ρ, outcomes := outcomes }) =
        .ok logicalOutputs ∧
      physicalOutputs.map (observe after initial) =
        logicalOutputs.map (EncodingSimulation.stateMap receipt.encoded.encoding.matrix) ∧
      Valid (AddressedExecution.GlobalSpace receipt.encoded.ranked.execution.code 1 place inventory)
        physicalOutputs := receipt.correct initial delivery ρ outcomes

#verify_clean source_bytes_fresh
#verify_clean target_bytes_fresh
#verify_clean surface_checked
#verify_clean metadata_checked
#verify_clean complete_encoded_artifact_accepted
#verify_clean collapsed_encoder_refused
#verify_clean wrong_logical_address_refused
#verify_clean source_operator_mutation_refused
#verify_clean target_preparation_mutation_refused
#verify_clean actual_encoded_artifacts_correct

end FormalRV.CompilerArtifactTests.EncodedControls

