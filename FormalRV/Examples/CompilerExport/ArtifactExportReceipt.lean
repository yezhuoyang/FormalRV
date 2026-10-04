import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Examples.CompilerExport.ArtifactEncodedReceipt
import FormalRV.Compile.Artifact.ArtifactText

/-!
A real parser -> Rules1 -> QEC artifact pair with a fully checked identity encoding, correct code
rank and signs, and a retained loop. The one-qubit distance-one code keeps the exact finite
matrix checks small. The endpoint takes any logical density matrix and derives every initial
codespace fact from the checked encoder.
-/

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

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ArtifactEncoded.qppm"
artifact_text_def targetBytes from "compiler/test/fixtures/translation/ArtifactEncoded.qec"

def code : CodeBlock := Encoded.target.codes[0]'(by decide)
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

def accepted (s t : String) (encoding : ExecutionEncoding.Witness 1 1 := identityEncoding) : Bool :=
  EncodedArtifact.check s t Encoded.source Encoded.target environment 1 1 place inventory rankProducer
    encoding 16 8 32

theorem source_bytes_fresh : some sourceBytes = Encoded.sourceText := by rfl
theorem target_bytes_fresh : targetBytes = Encoded.qecText := by rfl
theorem source_surface_checked :
    ArtifactSurface.checkSource sourceBytes Encoded.source = true :=
  DecodedControls.source_surface

theorem target_lines_same :
    ArtifactSurface.targetLines Encoded.target =
      ArtifactSurface.targetLines Parsed.Encoded.target := by rfl

theorem target_surface_checked :
    ArtifactSurface.checkTarget targetBytes Encoded.target = true := by
  unfold ArtifactSurface.checkTarget
  rw [target_lines_same]
  exact DecodedControls.target_surface

theorem surface_checked :
    ArtifactSurface.checkSource sourceBytes Encoded.source &&
      ArtifactSurface.checkTarget targetBytes Encoded.target = true := by
  rw [source_surface_checked, target_surface_checked]
  rfl

theorem metadata_checked : ArtifactMetadata.file Encoded.target = true := by rfl

def instructions : List TargetExecution.Action :=
  (TargetExecution.expand Encoded.target.gadgets 32 8 (CheckedExecution.targetContext environment)
    Encoded.target.body.spine).toOption.getD []

def execution : CheckedExecution.Certificate Encoded.source Encoded.target environment 1 place
    inventory 16 8 32 where
  code := code
  codeDeclared := by rfl
  body := DecodedControls.sourceBody
  sourceBody := by rfl
  shape := by rfl
  instructions := instructions
  expanded := rfl
  matched := by rfl
  operators := by rfl

def encoded : EncodedExecution.Certificate Encoded.source Encoded.target environment 1 1 place
    inventory 16 8 32 where
  ranked := { execution := execution, rank := ⟨rankWitness, by rfl⟩ }
  encoding := ⟨identityEncoding, DecodedControls.encoded.encoding.accepted⟩

theorem producer_supplies_rank :
    rankProducer encoded.ranked.execution.code = some encoded.ranked.rank.witness := by rfl

#verify_clean source_bytes_fresh
#verify_clean target_bytes_fresh
#verify_clean surface_checked
#verify_clean metadata_checked
#verify_clean execution
#verify_clean encoded
#verify_clean producer_supplies_rank
end FormalRV.CompilerArtifactTests.EncodedControls
