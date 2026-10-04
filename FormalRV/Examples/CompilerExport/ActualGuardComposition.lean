import FormalRV.Examples.CompilerExport.GuardCompositionFixtures
import FormalRV.Examples.CompilerExport.DynamicGuardedArtifact
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Actual parsed nested guards, rather than a hand-constructed target mutation. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Nested

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.CompilerArtifactTests
open AddressedPauliMatrix
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def produced := DynamicFileQuantum.certify source target {} rfl 2 0 1
  DynamicGuardedArtifact.place DynamicGuardedArtifact.inventory 128 8 128

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem correct (budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 2) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext {}) target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext {}) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 0)
        (sourceWidth := 1) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean accepted
#verify_clean correct

end FormalRV.CompilerExportTests.GuardComposition.Nested

namespace FormalRV.CompilerExportTests.GuardComposition.Empty

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.CompilerArtifactTests
open AddressedPauliMatrix
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def produced := DynamicFileQuantum.certify source target {} rfl 2 0 1
  DynamicGuardedArtifact.place DynamicGuardedArtifact.inventory 128 8 128

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem correct (budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 2) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext {}) target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext {}) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 0)
        (sourceWidth := 1) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean accepted
#verify_clean correct

end FormalRV.CompilerExportTests.GuardComposition.Empty
