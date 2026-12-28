import FormalRV.Compile.FileCertificate.CheckedArtifact
import FormalRV.Compile.Execution.EncodedExecution

/-!
# Rendered-artifact correctness with a checked encoding

This module certifies rendered-artifact correctness with a checked encoding and code dimension
(`check`, `certify`, `Certificate`). The exact surface association, metadata compatibility, code
rank and signs, source/target execution relation and logical-to-physical isometry all belong to one
certificate for the same files. Its theorem `Certificate.correct` accepts an arbitrary logical
density matrix; no initial physical codespace premise is supplied.
-/

namespace FormalRV.Compile.EncodedArtifact

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe Valid)
open EncodingIsometry (encodeDensity)

structure Certificate (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (physicalWidth logicalWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) where
  sourceSurface : ArtifactSurface.sourceLines source =
    some (ArtifactSurface.significantLines sourceText)
  targetSurface : ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target
  sourceNames : ArtifactMetadata.sourceFile source = true
  targetMetadata : ArtifactMetadata.file target = true
  encoded : EncodedExecution.Certificate source target environment physicalWidth logicalWidth place
    inventory loopBudget callFuel syntaxBudget

def certify (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (physicalWidth logicalWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate sourceText targetText source target environment physicalWidth
      logicalWidth place inventory loopBudget callFuel syntaxBudget) := do
  if hs : ArtifactSurface.checkSource sourceText source = true then
    if ht : ArtifactSurface.checkTarget targetText target = true then
      if hn : ArtifactMetadata.sourceFile source = true then
        if hm : ArtifactMetadata.file target = true then
          let encoded ← EncodedExecution.certify source target environment physicalWidth
            logicalWidth place inventory rankProducer encoding loopBudget callFuel syntaxBudget
          return ⟨ArtifactSurface.checkSource_sound _ _ hs,
            ArtifactSurface.checkTarget_sound _ _ ht, hn, hm, encoded⟩
        else throw "encoded artifact: target metadata is not reconstructible"
      else throw "encoded artifact: unsupported source syntax or invalid identifier"
    else throw "encoded artifact: QEC surface mismatch"
  else throw "encoded artifact: QPPM surface mismatch"

def check (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (physicalWidth logicalWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify sourceText targetText source target environment physicalWidth logicalWidth place
      inventory rankProducer encoding loopBudget callFuel syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (physicalWidth logicalWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check sourceText targetText source target environment physicalWidth logicalWidth place
      inventory rankProducer encoding loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate sourceText targetText source target environment physicalWidth logicalWidth
      place inventory loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hc : certify sourceText targetText source target environment physicalWidth
    logicalWidth place inventory rankProducer encoding loopBudget callFuel syntaxBudget with
  | ok certificate => exact ⟨certificate⟩
  | error message => simp [hc] at h

/-- The actual associated artifacts agree through the checked logical-to-physical encoder,
with correct declared rank and consistent signs. No codespace premise is assumed. -/
theorem Certificate.correct
    {sourceText targetText : String} {source : SourceFile} {target : File}
    {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate sourceText targetText source target environment physicalWidth logicalWidth
      place inventory loopBudget callFuel syntaxBudget)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactSurface.sourceLines source = some (ArtifactSurface.significantLines sourceText) ∧
    ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target ∧
    c.encoded.encoding.matrix.conjTranspose * c.encoded.encoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.encoded.ranked.execution.code) +
      c.encoded.ranked.execution.code.k = c.encoded.ranked.execution.code.n ∧
    CodeRankCertificate.SignedConsistent c.encoded.ranked.execution.code ∧
    ∃ after logicalOutputs physicalOutputs,
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
            c.encoded.ranked.execution.code delivery)
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body { quantum := encodeDensity c.encoded.encoding.matrix ρ, outcomes := outcomes } =
        .ok physicalOutputs ∧
      Instrument.eval
          (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel c.encoded.encoding.witness)
            c.encoded.ranked.execution.code (CheckedExecution.addressing environment))
          source.gadgets callFuel (CheckedExecution.sourceContext environment)
            c.encoded.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      physicalOutputs.map (observe after initial) =
        logicalOutputs.map (EncodingSimulation.stateMap c.encoded.encoding.matrix) ∧
      Valid (AddressedExecution.GlobalSpace c.encoded.ranked.execution.code physicalWidth place
        inventory) physicalOutputs :=
  ⟨c.sourceSurface, c.targetSurface, c.encoded.correct initial delivery ρ outcomes⟩

#verify_clean check_sound
#verify_clean Certificate.correct

end FormalRV.Compile.EncodedArtifact
