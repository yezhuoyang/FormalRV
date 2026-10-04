import FormalRV.Examples.CompilerExport.ArtifactEncodedReceipt
import FormalRV.Compile.FileCertificate.ArtifactCertification

namespace FormalRV.CompilerArtifactTests.DecodedControls

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe)
open EncodingIsometry (encodeDensity)
open ReadControls (sourceBytes targetBytes)

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def receipt : DecodedArtifact.Certificate sourceBytes targetBytes environment 1 1 place
    inventory 16 8 32 where
  source := parsedSource
  target := parsedTarget
  sourceRead := ReadControls.source_read
  targetRead := ReadControls.target_read
  sourceSurface := ArtifactSurface.checkSource_sound _ _ source_surface
  targetSurface := ArtifactSurface.checkTarget_sound _ _ target_surface
  sourceNames := source_metadata
  targetMetadata := target_metadata
  encoded := encoded

def canonicalReceipt : CanonicalDecodedArtifact.Certificate sourceBytes targetBytes
    environment 1 1 1 place inventory 16 8 32 where
  decoded := receipt
  capacity := by decide
  canonical := by decide
  input := ⟨by decide⟩
private theorem producer_supplies_rank :
    rankProducer receipt.encoded.ranked.execution.code = some receipt.encoded.ranked.rank.witness := by rfl

private theorem decoded_produced :
    DecodedArtifact.certify sourceBytes targetBytes environment 1 1 place inventory rankProducer
      identityEncoding 16 8 32 = .ok receipt :=
  ArtifactCertification.decoded_certify receipt rankProducer producer_supplies_rank

private theorem canonical_produced :
    CanonicalDecodedArtifact.certify sourceBytes targetBytes environment 1 1 1 place inventory
      rankProducer identityEncoding 16 8 32 = .ok canonicalReceipt :=
  ArtifactCertification.canonical_certify canonicalReceipt rankProducer producer_supplies_rank
def accepted (source target : String) : Bool :=
  DecodedArtifact.check source target environment 1 1 place inventory rankProducer identityEncoding 16 8 32

theorem independently_decoded_artifact_accepted : accepted sourceBytes targetBytes = true := by
  exact ArtifactCertification.decoded_check receipt rankProducer producer_supplies_rank

/-- The same independently parsed raw artifacts execute to equal logical outputs after decoding,
for arbitrary logical input and initial C/M records. No physical codespace premise is supplied. -/
theorem independently_decoded_execution_correct
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density 1))
    (ρ : Density 1) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactRead.source sourceBytes = some receipt.source ∧
    ArtifactRead.target targetBytes = some receipt.target ∧
    ∃ after logicalOutputs,
      Instrument.eval
          (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel receipt.encoded.encoding.witness)
            receipt.encoded.ranked.execution.code (CheckedExecution.addressing environment))
          receipt.source.gadgets 8 (CheckedExecution.sourceContext environment)
          receipt.encoded.ranked.execution.body (observe {} initial { quantum := ρ, outcomes := outcomes }) =
        .ok logicalOutputs ∧
      (TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model 1 place)
            receipt.encoded.ranked.execution.code delivery)
          receipt.target.gadgets 32 8 (CheckedExecution.targetContext environment) receipt.target.body
          { quantum := encodeDensity receipt.encoded.encoding.matrix ρ, outcomes := outcomes }).map
        (List.map (fun branch ↦ ExecutionObservation.decodeState receipt.encoded.encoding.matrix
          (observe after initial branch))) = .ok logicalOutputs :=
  ⟨receipt.sourceRead, receipt.targetRead,
    ExecutionObservation.logical_execution_correct receipt.encoded initial delivery ρ outcomes⟩

def canonicalAccepted (capacity : Nat) : Bool :=
  (CanonicalDecodedArtifact.certify sourceBytes targetBytes environment 1 1 capacity place inventory
    rankProducer identityEncoding 16 8 32).isOk

theorem canonical_artifact_accepted : canonicalAccepted 1 = true := by
  exact ArtifactCertification.canonical_isOk canonicalReceipt rankProducer producer_supplies_rank

theorem excessive_data_capacity_refused : canonicalAccepted 2 = false := by
  unfold canonicalAccepted CanonicalDecodedArtifact.certify
  rw [decoded_produced]
  rfl
/-- This endpoint fixes the source register numbering independently of the encoder witness. -/
theorem canonical_raw_artifacts_correct
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density 1))
    (ρ : Density 1) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactRead.source sourceBytes = some canonicalReceipt.decoded.source ∧
    ArtifactRead.target targetBytes = some canonicalReceipt.decoded.target ∧
    ∃ after logicalOutputs,
      Instrument.eval (CanonicalSourceExecution.sourceLeaf 1 1)
          canonicalReceipt.decoded.source.gadgets 8 (CheckedExecution.sourceContext environment)
          canonicalReceipt.decoded.encoded.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      (TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model 1 place)
            canonicalReceipt.decoded.encoded.ranked.execution.code delivery)
          canonicalReceipt.decoded.target.gadgets 32 8 (CheckedExecution.targetContext environment)
          canonicalReceipt.decoded.target.body
          { quantum := encodeDensity canonicalReceipt.decoded.encoded.encoding.matrix ρ,
            outcomes := outcomes }).map
        (List.map (fun branch ↦ ExecutionObservation.decodeState
          canonicalReceipt.decoded.encoded.encoding.matrix (observe after initial branch))) =
        .ok logicalOutputs := canonicalReceipt.correct initial delivery ρ outcomes

#verify_clean independently_decoded_artifact_accepted
#verify_clean independently_decoded_execution_correct
#verify_clean canonical_artifact_accepted
#verify_clean excessive_data_capacity_refused
#verify_clean canonical_raw_artifacts_correct

end FormalRV.CompilerArtifactTests.DecodedControls


