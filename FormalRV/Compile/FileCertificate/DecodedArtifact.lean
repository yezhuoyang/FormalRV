import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.FileCertificate.EncodedArtifact

/-!
# Surface decoding followed by checked logical-to-physical execution

This module decodes both surfaces independently and then checks logical-to-physical execution
(`check`, `certify`, `Certificate`). Neither AST is supplied by the caller or the OCaml exporter:
both are produced by the total restricted reader, and unsupported surface forms refuse. The receipt
identifies the decoder's actual results (`Certificate.ast_unique`) and proves their code dimension,
sign consistency, isometric encoding and branch/record agreement (`check_sound`,
`Certificate.correct`).
-/

namespace FormalRV.Compile.DecodedArtifact

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe Valid)
open EncodingIsometry (encodeDensity)

structure Certificate (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  source : SourceFile
  target : File
  sourceRead : ArtifactRead.source sourceText = some source
  targetRead : ArtifactRead.target targetText = some target
  sourceSurface : ArtifactSurface.sourceLines source =
    some (ArtifactSurface.significantLines sourceText)
  targetSurface : ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target
  sourceNames : ArtifactMetadata.sourceFile source = true
  targetMetadata : ArtifactMetadata.file target = true
  encoded : EncodedExecution.Certificate source target environment physicalWidth logicalWidth place
    inventory loopBudget callFuel syntaxBudget

def certify (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate sourceText targetText environment physicalWidth logicalWidth place
      inventory loopBudget callFuel syntaxBudget) :=
  match hs : ArtifactRead.source sourceText with
  | none => .error "decoded artifact: unsupported or invalid QPPM surface"
  | some source =>
    match ht : ArtifactRead.target targetText with
    | none => .error "decoded artifact: unsupported or invalid QEC surface"
    | some target => do
      let associated ← EncodedArtifact.certify sourceText targetText source target environment
        physicalWidth logicalWidth place inventory rankProducer encoding loopBudget callFuel
        syntaxBudget
      return ⟨source, target, hs, ht, associated.sourceSurface, associated.targetSurface,
        associated.sourceNames, associated.targetMetadata, associated.encoded⟩

def check (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify sourceText targetText environment physicalWidth logicalWidth place inventory
    rankProducer encoding loopBudget callFuel syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (sourceText targetText : String) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check sourceText targetText environment physicalWidth logicalWidth place inventory
    rankProducer encoding loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate sourceText targetText environment physicalWidth logicalWidth place
    inventory loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hc : certify sourceText targetText environment physicalWidth logicalWidth place inventory
      rankProducer encoding loopBudget callFuel syntaxBudget with
  | ok certificate => exact ⟨certificate⟩
  | error message => simp [hc] at h

/-- The accepted artifact relation cannot attach two different semantic ASTs to the same text.
This uniqueness comes from independent decoding, rather than a claim that pretty-printing
all implementation records is injective. -/
theorem Certificate.ast_unique
    {sourceText targetText : String} {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c d : Certificate sourceText targetText environment physicalWidth logicalWidth place inventory
      loopBudget callFuel syntaxBudget) : c.source = d.source ∧ c.target = d.target :=
  ⟨Option.some.inj (c.sourceRead.symm.trans d.sourceRead),
    Option.some.inj (c.targetRead.symm.trans d.targetRead)⟩

/-- Independent parsed files agree on every branch and source-visible record for arbitrary
logical input. There is no caller-supplied AST and no initial physical codespace premise. -/
theorem Certificate.correct
    {sourceText targetText : String} {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate sourceText targetText environment physicalWidth logicalWidth place inventory
      loopBudget callFuel syntaxBudget)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ArtifactRead.source sourceText = some c.source ∧
    ArtifactRead.target targetText = some c.target ∧
    c.encoded.encoding.matrix.conjTranspose * c.encoded.encoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.encoded.ranked.execution.code) +
      c.encoded.ranked.execution.code.k = c.encoded.ranked.execution.code.n ∧
    CodeRankCertificate.SignedConsistent c.encoded.ranked.execution.code ∧
    ∃ after logicalOutputs physicalOutputs,
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
            c.encoded.ranked.execution.code delivery)
          c.target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          c.target.body { quantum := encodeDensity c.encoded.encoding.matrix ρ, outcomes := outcomes } =
        .ok physicalOutputs ∧
      Instrument.eval
          (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel c.encoded.encoding.witness)
            c.encoded.ranked.execution.code (CheckedExecution.addressing environment))
          c.source.gadgets callFuel (CheckedExecution.sourceContext environment)
            c.encoded.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      physicalOutputs.map (observe after initial) =
        logicalOutputs.map (EncodingSimulation.stateMap c.encoded.encoding.matrix) ∧
      Valid (AddressedExecution.GlobalSpace c.encoded.ranked.execution.code physicalWidth place
        inventory) physicalOutputs :=
  ⟨c.sourceRead, c.targetRead, c.encoded.correct initial delivery ρ outcomes⟩

#verify_clean check_sound
#verify_clean Certificate.ast_unique
#verify_clean Certificate.correct

end FormalRV.Compile.DecodedArtifact
