import FormalRV.Examples.CompilerExport.PreparationRebindControls
import FormalRV.Examples.CompilerExport.PreparationPhysicalControls
import FormalRV.Examples.CompilerExport.PreparationCanonicalControls
import FormalRV.Examples.CompilerExport.ArtifactPreparationRead
import FormalRV.Compile.FileCertificate.DecodedPreparation

/-! The repeated-preparation receipt is tied directly to the independently parsed raw files. -/

namespace FormalRV.CompilerArtifactTests.PreparationDecodedControls

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open PreparationRebindControls

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev sourceText : String := ReadControls.preparationSourceBytes
abbrev targetText : String := ReadControls.preparationTargetBytes
abbrev parsedSource : SourceFile := Parsed.RepeatPreparation.source
abbrev parsedTarget : File := Parsed.RepeatPreparation.target

theorem source_read : ArtifactRead.source sourceText = some parsedSource :=
  ReadControls.preparation_source_read

theorem target_read : ArtifactRead.target targetText = some parsedTarget :=
  ReadControls.preparation_target_read

def parsedExecution : CheckedPreparationExecution.Certificate parsedSource parsedTarget
    {} 2 place inventory 1000 8 128 where
  code := code
  codeDeclared := by decide
  rank := receipt.rank
  body := body
  sourceBody := by decide
  shape := by decide
  instructions := instructions
  expanded := rfl
  after := finalCursor
  matched := fullDerivation
  operators := by decide

def decoded : DecodedPreparation.Certificate sourceText targetText {} 2 place inventory 1000 8 128 where
  source := parsedSource
  target := parsedTarget
  sourceRead := source_read
  targetRead := target_read
  sourceSurface := by
    apply ArtifactSurface.checkSource_sound
    unfold ArtifactSurface.checkSource ArtifactSurface.significantChars sourceText
      ReadControls.preparationSourceBytes
    simp only [String.toList_ofList]
    decide
  targetSurface := by
    apply ArtifactSurface.checkTarget_sound
    unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars targetText
      ReadControls.preparationTargetBytes
    simp only [String.toList_ofList]
    decide
  sourceNames := by decide
  targetMetadata := by decide
  execution := parsedExecution

noncomputable def physicalEvidence : PhysicalPreparation.Evidence (logicalWidth := 1) parsedExecution logical services observations where
  compatible := PreparationPhysicalControls.projected_compatible
  servicesValid := services_valid
  servicesNormalized := PreparationPhysicalControls.services_normalized
  encoding := initialEncoding
  initialObservation := initialObservation
  finalObservation := (PreparationPhysicalControls.observations_trace finalCursor.ports).certificate _

/-- For arbitrary logical input, both raw files parse to the programs whose complete
preparation, rebinding and measurement executions are related by the proved observation. -/
theorem actual_decoded_repeated_preparation_correct (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : AddressedPauliMatrix.Density 1) :
    ArtifactRead.source sourceText = some parsedSource ∧
    ArtifactRead.target targetText = some parsedTarget ∧
    initialEncoding.matrix.conjTranspose * initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
        parsedTarget.gadgets 128 8 (CheckedExecution.targetContext {}) parsedTarget.body
        { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
      Instrument.eval (sourceLeaf logical) parsedSource.gadgets 8
        (CheckedExecution.sourceContext {}) body { quantum := ρ, records := initial } =
          .ok (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code 2 place inventory) outputs ∧
      (∀ state ∈ outputs, Matrix.trace ((observations finalCursor.ports).run state.quantum) =
        Matrix.trace state.quantum) ∧
      (∀ event : (FormalRV.QParamPPM.CReg → Nat → Bool) → Bool,
        ExecutionObservation.eventWeight event
          (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) =
        ExecutionObservation.eventWeight event (outputs.map (ExecutionSimulation.observe finalCursor.records initial))) :=
  decoded.physical_correct (logicalWidth := 1) logical services observations physicalEvidence initial outcomes ρ

noncomputable def canonicalEvidence : CanonicalPreparationExecution.Evidence parsedExecution 0 1
    services observations where
  physical := {
    compatible := PreparationCanonicalControls.projected_compatible
    servicesValid := services_valid
    servicesNormalized := PreparationPhysicalControls.services_normalized
    encoding := initialEncoding
    initialObservation := initialObservation
    finalObservation := (PreparationPhysicalControls.observations_trace finalCursor.ports).certificate _ }
  sourceChecked := by decide
  input := ⟨by decide⟩
  codeEncoder := PreparationCanonicalControls.evidence.codeEncoder
  deliveryLayout := PreparationCanonicalControls.evidence.deliveryLayout
  output := PreparationCanonicalControls.evidence.output

/-- The raw files satisfy canonical source semantics, checked physical delivery addresses,
and the newest output-port interpretation. Every quantum input and visible event is covered. -/
theorem actual_canonical_decoded_preparation_correct (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : AddressedPauliMatrix.Density 1) :
    ArtifactRead.source sourceText = some parsedSource ∧
    ArtifactRead.target targetText = some parsedTarget ∧
    initialEncoding.matrix.conjTranspose * initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
        parsedTarget.gadgets 128 8 (CheckedExecution.targetContext {}) parsedTarget.body
        { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) parsedSource.gadgets 8
        (CheckedExecution.sourceContext {}) body { quantum := ρ, records := initial } =
          .ok (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code 2 place inventory) outputs ∧
      (∀ state ∈ outputs, Matrix.trace ((observations finalCursor.ports).run state.quantum) =
        Matrix.trace state.quantum) ∧
      (∀ event : (FormalRV.QParamPPM.CReg → Nat → Bool) → Bool,
        ExecutionObservation.eventWeight event
          (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) =
        ExecutionObservation.eventWeight event (outputs.map (ExecutionSimulation.observe finalCursor.records initial))) :=
  decoded.canonical_correct (logicalWidth := 1) (dataCapacity := 0) services observations
    canonicalEvidence initial outcomes ρ

#verify_clean source_read
#verify_clean target_read
#verify_clean actual_decoded_repeated_preparation_correct
#verify_clean actual_canonical_decoded_preparation_correct

end FormalRV.CompilerArtifactTests.PreparationDecodedControls

