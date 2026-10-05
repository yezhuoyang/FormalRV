import FormalRV.Examples.CompilerExport.ArtifactEncodedRead
import FormalRV.Compile.FileCertificate.DecodedArtifact
import FormalRV.Compile.Execution.ExecutionObservation
import FormalRV.Compile.FileCertificate.CanonicalDecodedArtifact

/-!
The accepted artifact pair is independently decoded inside Lean, retaining its parameter loop.
No OCaml-exported AST is supplied to the checker. The actual files include the full canonical
merged-code specification and explicit |+> preparation, extraction, decoding and split.
-/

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

def code : CodeBlock := ⟨"Surface", 1, 1, 1, [], [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0])], [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0])], []⟩
def environment : Environment := { vars := [("n", 2)] }
def place : Placement := fun address index ↦ address.2 + index
def inventory : List GroundFactor := [("LogicData", 0, 0, .z)]
def rankWitness : CodeRankCertificate.Witness code where
  rank := 0
  basisIndex := Fin.elim0
  dual := Fin.elim0
  coefficients := fun _ ↦ Fin.elim0
def rankProducer : RankedExecution.WitnessProducer := RankedExecution.onlyWitness code rankWitness
def identityEncoding : ExecutionEncoding.Witness 1 1 where
  orbitCount := 1
  address := fun pair ↦ pair.2
  logicalBase := fun address ↦ address.2

abbrev parsedSource := Parsed.Encoded.source
abbrev parsedTarget := Parsed.Encoded.target

theorem source_surface : ArtifactSurface.checkSource sourceBytes parsedSource = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl
#verify_clean source_surface

theorem target_surface : ArtifactSurface.checkTarget targetBytes parsedTarget = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  rfl
#verify_clean target_surface

theorem source_metadata : ArtifactMetadata.sourceFile parsedSource = true := by rfl
#verify_clean source_metadata

theorem target_metadata : ArtifactMetadata.file parsedTarget = true := by rfl
#verify_clean target_metadata

def sourceBody : QParamPPMAST := parsedSource.progBody.getD .nop

def instructions : List TargetExecution.Action :=
  (TargetExecution.expand parsedTarget.gadgets 32 8 (CheckedExecution.targetContext environment)
    parsedTarget.body.spine).toOption.getD []

def execution : CheckedExecution.Certificate parsedSource parsedTarget environment 1 place inventory 16 8 32 where
  code := code
  codeDeclared := by rfl
  body := sourceBody
  sourceBody := by rfl
  shape := by rfl
  instructions := instructions
  expanded := rfl
  matched := by rfl
  operators := by rfl
#verify_clean execution

def encoded : EncodedExecution.Certificate parsedSource parsedTarget environment 1 1 place inventory 16 8 32 where
  ranked := { execution := execution, rank := ⟨rankWitness, by rfl⟩ }
  encoding := ⟨identityEncoding, by rfl⟩
#verify_clean encoded

end FormalRV.CompilerArtifactTests.DecodedControls