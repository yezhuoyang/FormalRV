import FormalRV.Compile.Execution.CanonicalSourceExecution
import FormalRV.Compile.FileCertificate.DecodedArtifact

/-!
# Raw files with canonical source registers and decoded branch equality

This module certifies raw accepted files with fixed canonical source registers and decoded target
branch equality (`certify`, `Certificate`, `Certificate.execution`, `Certificate.correct`).
-/

namespace FormalRV.Compile.CanonicalDecodedArtifact

open FormalRV.QParamPPM
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe)
open EncodingIsometry (encodeDensity)

structure Certificate (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) where
  decoded : DecodedArtifact.Certificate sourceText targetText environment physicalWidth logicalWidth
    place inventory loopBudget callFuel syntaxBudget
  capacity : dataCapacity ≤ logicalWidth
  canonical : CanonicalSourceExecution.check decoded.encoded.ranked.execution.code
    (CheckedExecution.addressing environment) decoded.encoded.encoding.witness dataCapacity
    (SourceExecution.expand decoded.source.gadgets callFuel
      (CheckedExecution.sourceContext environment) decoded.encoded.ranked.execution.body) = true
  input : CanonicalInput.Certificate decoded.source decoded.encoded.ranked.execution.code
    environment
    physicalWidth logicalWidth dataCapacity place inventory decoded.encoded.encoding.witness

def certify (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate sourceText targetText environment physicalWidth logicalWidth
      dataCapacity place inventory loopBudget callFuel syntaxBudget) := do
  let decoded ← DecodedArtifact.certify sourceText targetText environment physicalWidth logicalWidth
    place inventory rankProducer encoding loopBudget callFuel syntaxBudget
  if hc : dataCapacity ≤ logicalWidth then
    if h : CanonicalSourceExecution.check decoded.encoded.ranked.execution.code
        (CheckedExecution.addressing environment) decoded.encoded.encoding.witness dataCapacity
        (SourceExecution.expand decoded.source.gadgets callFuel
          (CheckedExecution.sourceContext environment)
          decoded.encoded.ranked.execution.body) = true then
      if hi : CanonicalInput.check decoded.source decoded.encoded.ranked.execution.code environment
          dataCapacity place inventory decoded.encoded.encoding.witness = true then
        return ⟨decoded, hc, h, ⟨hi⟩⟩
      else throw "canonical decoded artifact: declared inputs lack canonical encoded block coverage"
    else throw "canonical decoded artifact: encoding layout changes a source register index"
  else throw "canonical decoded artifact: data capacity exceeds logical width"

def Certificate.execution
    (c : Certificate sourceText targetText environment physicalWidth logicalWidth dataCapacity
      place inventory loopBudget callFuel syntaxBudget) :
    CanonicalSourceExecution.Certificate c.decoded.source c.decoded.target environment physicalWidth
      logicalWidth dataCapacity place inventory loopBudget callFuel syntaxBudget :=
  ⟨c.decoded.encoded, c.capacity, c.canonical, c.input⟩

theorem Certificate.correct
    {sourceText targetText : String} {environment : Environment}
    {physicalWidth logicalWidth dataCapacity : Nat} {place : Placement}
    {inventory : List GroundFactor} {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate sourceText targetText environment physicalWidth logicalWidth dataCapacity
      place inventory loopBudget callFuel syntaxBudget)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactRead.source sourceText = some c.decoded.source ∧
    ArtifactRead.target targetText = some c.decoded.target ∧
    ∃ after logicalOutputs,
      Instrument.eval (CanonicalSourceExecution.sourceLeaf dataCapacity logicalWidth)
          c.decoded.source.gadgets callFuel (CheckedExecution.sourceContext environment)
          c.decoded.encoded.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      (TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
            c.decoded.encoded.ranked.execution.code delivery)
          c.decoded.target.gadgets syntaxBudget callFuel
            (CheckedExecution.targetContext environment)
          c.decoded.target.body
          { quantum := encodeDensity c.decoded.encoded.encoding.matrix ρ,
            outcomes := outcomes }).map
        (List.map (fun branch ↦ ExecutionObservation.decodeState c.decoded.encoded.encoding.matrix
          (observe after initial branch))) = .ok logicalOutputs :=
  ⟨c.decoded.sourceRead, c.decoded.targetRead, c.execution.correct initial delivery ρ outcomes⟩

#verify_clean Certificate.correct

end FormalRV.Compile.CanonicalDecodedArtifact
