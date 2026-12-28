import FormalRV.Compile.Artifact.ArtifactMetadata

/-!
# Associating the rendered artifact with the quantum certificate

This module associates the actual source/output surface with the existing quantum translation
certificate (`check`, `certify`, `Certificate`, `check_sound`, `Certificate.correct`). The raw
strings are checked independently against total renderers, and all erased target metadata must
satisfy the conservative reconstruction check.

This establishes a checked rendered-artifact relation, not correctness of the OCaml executable or an
arbitrary legacy parser. File-system I/O supplies the strings; the kernel checks the relationship
and quantum proof after the strings have been embedded in a Lean declaration.
-/

namespace FormalRV.Compile.CheckedArtifact

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation (Environment GroundFactor)
open FormalRV.Compile.AddressedPauliMatrix (Placement Density)
open FormalRV.Compile.ExecutionSimulation (observe Valid)

structure Certificate (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  sourceSurface : ArtifactSurface.sourceLines source =
    some (ArtifactSurface.significantLines sourceText)
  targetSurface : ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target
  sourceNames : ArtifactMetadata.sourceFile source = true
  targetMetadata : ArtifactMetadata.file target = true
  quantum : CheckedExecution.Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget

def certify (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget) := do
  if hs : ArtifactSurface.checkSource sourceText source = true then
    if ht : ArtifactSurface.checkTarget targetText target = true then
      if hn : ArtifactMetadata.sourceFile source = true then
        if hm : ArtifactMetadata.file target = true then
          let quantum ← CheckedExecution.certify source target environment width place inventory
            loopBudget callFuel syntaxBudget
          return ⟨ArtifactSurface.checkSource_sound _ _ hs,
            ArtifactSurface.checkTarget_sound _ _ ht, hn, hm, quantum⟩
        else throw "artifact certificate: erased target metadata or names are not reconstructible"
      else throw "artifact certificate: unsupported source syntax or invalid identifier"
    else throw "artifact certificate: QEC text differs from the independent surface renderer"
  else throw "artifact certificate: QPPM text differs from the independent surface renderer"

def check (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  (certify sourceText targetText source target environment width place inventory
    loopBudget callFuel syntaxBudget).isOk

theorem check_sound (sourceText targetText : String) (source : SourceFile) (target : File)
    (environment : Environment) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hr : certify sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget with
  | ok certificate => exact ⟨certificate⟩
  | error message => simp [hr, Except.isOk, Except.toBool] at h

/-- The checked surface pair carries the actual source/target branch-and-record equality.
The initial codespace premise and fragment boundary are exactly those of `CheckedExecution`. -/
theorem Certificate.correct
    {sourceText targetText : String} {source : SourceFile} {target : File}
    {environment : Environment} {width : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (certificate : Certificate sourceText targetText source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    (state : TargetExecution.State (Density width))
    (hstate : AddressedExecution.GlobalSpace certificate.quantum.code width place inventory
      state.quantum) :
    ArtifactSurface.sourceLines source = some (ArtifactSurface.significantLines sourceText) ∧
    ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target ∧
    ∃ after outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) certificate.quantum.code
        delivery)
        target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
        target.body state =
          .ok outputs ∧
      Instrument.eval
          (ExecutionLaws.sourceLeaf (AddressedExecution.model width place) certificate.quantum.code
            (CheckedExecution.addressing environment))
          source.gadgets callFuel (CheckedExecution.sourceContext environment)
          certificate.quantum.body
          (observe {} initial state) = .ok (outputs.map (observe after initial)) ∧
      Valid (AddressedExecution.GlobalSpace certificate.quantum.code width place inventory)
      outputs :=
  ⟨certificate.sourceSurface, certificate.targetSurface,
    certificate.quantum.correct initial delivery state hstate⟩

#verify_clean check_sound
#verify_clean Certificate.correct

end FormalRV.Compile.CheckedArtifact
