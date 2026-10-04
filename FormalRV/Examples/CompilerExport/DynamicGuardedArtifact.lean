import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Examples.CompilerExport.ArtifactGuardedRead

/-! The independently read guarded-overwrite files use the common quantum producer.
Only placement, inventory and finite capacities are supplied; no local quantum model is supplied. -/
namespace FormalRV.CompilerArtifactTests.DynamicGuardedArtifact

open FormalRV.Compile
open FormalRV.QParamPPM
open AddressedPauliMatrix
open scoped ComplexOrder

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦ 1 - address.2

def inventory : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def produced := DynamicFileQuantum.certify Parsed.GuardedOverwrite.source
  Parsed.GuardedOverwrite.target {} rfl 2 0 1 place inventory 128 8 128

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem declared_input : certificate.inputWidth = 0 := by decide +kernel

theorem short_source_refused :
    (DynamicFileQuantum.certify Parsed.GuardedOverwrite.source Parsed.GuardedOverwrite.target
      {} rfl 2 0 0 place inventory 128 8 128).isOk = false := by decide +kernel

theorem aliased_storage_refused :
    (DynamicFileQuantum.certify Parsed.GuardedOverwrite.source Parsed.GuardedOverwrite.target
      {} rfl 2 0 1 (fun _ _ ↦ 0) inventory 128 8 128).isOk = false := by decide +kernel

noncomputable def start (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) : GuardedObservation.State (Density 2) :=
  ⟨DynamicFileStructure.initialCursor {},
    ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩

noncomputable def outputs (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :=
  certificate.structural.replay.plan.run (CursorFileExecution.leaf certificate.structural)
    (start outcomes ρ)

noncomputable def observed (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :=
  (outputs outcomes ρ).map (CursorFileExecution.observation (dataCapacity := 0)
    (sourceWidth := 1) certificate.structural initial)

theorem raw_correct (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    ArtifactRead.source GuardedRead.sourceBytes = some Parsed.GuardedOverwrite.source ∧
    ArtifactRead.target GuardedRead.targetBytes = some Parsed.GuardedOverwrite.target ∧
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      Parsed.GuardedOverwrite.target.gadgets 128 8 (CheckedExecution.targetContext {})
        Parsed.GuardedOverwrite.target.body (start outcomes ρ).physical =
      .ok ((outputs outcomes ρ).map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) Parsed.GuardedOverwrite.source.gadgets 8
      (CheckedExecution.sourceContext {}) (Parsed.GuardedOverwrite.source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
      .ok (observed initial outcomes ρ) ∧
    ∀ event : (CReg → Nat → Bool) → Bool,
      ExecutionObservation.eventWeight event (observed initial outcomes ρ) =
        ExecutionObservation.eventWeight event ((outputs outcomes ρ).map (fun next ↦
          ExecutionSimulation.observe next.cursor.records initial next.physical)) := by
  have h := certificate.correct initial outcomes ρ
  exact ⟨GuardedRead.source_read, GuardedRead.target_read, h.1, h.2.1, h.2.2.2⟩

theorem normalized (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) (positive : ρ.PosSemidef) (unit : Matrix.trace ρ = 1) :
    (∀ next ∈ observed initial outcomes ρ, next.quantum.PosSemidef) ∧
    ((observed initial outcomes ρ).map (fun next ↦ Matrix.trace next.quantum)).sum = 1 ∧
    ∀ event : (CReg → Nat → Bool) → Bool,
      0 ≤ ExecutionObservation.eventWeight event (observed initial outcomes ρ) ∧
        ExecutionObservation.eventWeight event (observed initial outcomes ρ) ≤ 1 :=
  DynamicFileProbability.normalized certificate initial outcomes ρ positive unit

#verify_clean accepted
#verify_clean certificate
#verify_clean declared_input
#verify_clean short_source_refused
#verify_clean aliased_storage_refused
#verify_clean raw_correct
#verify_clean normalized

end FormalRV.CompilerArtifactTests.DynamicGuardedArtifact
