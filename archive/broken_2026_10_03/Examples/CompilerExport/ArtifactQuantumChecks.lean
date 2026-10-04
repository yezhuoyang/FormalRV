import FormalRV.Compile.ArtifactQuantum
import FormalRV.Examples.CompilerExport.ArtifactRotationRead

/-! The actual rotation/preparation example reaches the quantum checker from file text.
Mutated code and preparation bands still parse, but cannot acquire quantum certificates. -/
namespace FormalRV.CompilerExportTests.ArtifactQuantumChecks

open FormalRV.Compile
open AddressedPauliMatrix TranslationValidation
open ArtifactRotationRead (sourceBytes targetBytes parsedTarget source_read target_read)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def environment : Environment := { vars := [("e", 3)] }

def place : Placement := fun address _ ↦
  if address.1 = "LogicData" then 0 else 1 + address.2

def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def candidate := ArtifactQuantum.certify sourceBytes targetBytes environment rfl
  3 1 3 place inventory 32 8 32

private def quantumCandidate := DynamicFileQuantum.certify RotationContextFixture.source
  parsedTarget environment rfl 3 1 3 place inventory 32 8 32

private theorem quantum_accepted : quantumCandidate.isOk = true := by decide +kernel

theorem accepted : candidate.isOk = true := by
  unfold candidate
  rw [ArtifactQuantum.certify_isOk source_read target_read]
  exact quantum_accepted

#verify_clean accepted

-- Keep parsing evidence separate from projections of the quantum receipt. Extracting the
-- raw candidate here makes reduction repeat the complete character-level parser.
def certificate : ArtifactQuantum.Certificate sourceBytes targetBytes environment
    3 1 3 place inventory 32 8 32 :=
  ⟨RotationContextFixture.source, parsedTarget, source_read, target_read,
    quantumCandidate.toOption.get (by
      simpa only [Except.isOk, Except.toBool] using quantum_accepted)⟩

artifact_text_def wrongPreparationBytes from
  "compiler/test/fixtures/translation/RotationWrongPreparation.qec"
artifact_text_def wrongCodeBytes from "compiler/test/fixtures/translation/RotationWrongCode.qec"

artifact_qec_def wrongPreparation := ArtifactRead.target wrongPreparationBytes
artifact_qec_def wrongCode := ArtifactRead.target wrongCodeBytes

theorem preparation_read : ArtifactRead.target wrongPreparationBytes = some wrongPreparation := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars
    wrongPreparationBytes
  simp only [String.toList_ofList]
  decide +kernel

#verify_clean preparation_read

theorem code_read : ArtifactRead.target wrongCodeBytes = some wrongCode := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars
    wrongCodeBytes
  simp only [String.toList_ofList]
  decide +kernel

#verify_clean code_read

theorem wrong_preparation_refused :
    (ArtifactQuantum.certify sourceBytes wrongPreparationBytes environment rfl
      3 1 3 place inventory 32 8 32).isOk = false := by
  rw [ArtifactQuantum.certify_isOk source_read preparation_read]
  decide +kernel

#verify_clean wrong_preparation_refused

theorem invalid_code_refused :
    (ArtifactQuantum.certify sourceBytes wrongCodeBytes environment rfl
      3 1 3 place inventory 32 8 32).isOk = false := by
  rw [ArtifactQuantum.certify_isOk source_read code_read]
  decide +kernel

#verify_clean invalid_code_refused

theorem actual_files_correct (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density certificate.quantum.inputWidth) :
    let c := certificate.quantum
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    ((ArtifactRead.target targetBytes).map fun target ↦
      GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets
        budget fuel (CheckedExecution.targetContext environment) target.body start.physical) =
      some (.ok (outputs.map GuardedObservation.State.physical)) ∧
    ((ArtifactRead.source sourceBytes).map fun source ↦
      FormalRV.QParamPPM.Instrument.eval (CanonicalPreparation.sourceLeaf 1 3) source.gadgets
        fuel (CheckedExecution.sourceContext environment) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩) =
      some (.ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
        (sourceWidth := 3) c.structural initial))) :=
  certificate.correct budget fuel hb hf initial outcomes ρ

#verify_clean actual_files_correct

end FormalRV.CompilerExportTests.ArtifactQuantumChecks
