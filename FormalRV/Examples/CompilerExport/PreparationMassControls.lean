import FormalRV.Compile.Preparation.PreparationMass
import FormalRV.Examples.CompilerExport.PreparationPhysicalControls
import FormalRV.Examples.CompilerExport.PreparationTraceControls

/-! Total physical mass for the actual repeated T/Y preparation and a scaling counterexample. -/

namespace FormalRV.Examples.CompilerExport.PreparationMassControls

open FormalRV.Compile
open FormalRV.CompilerArtifactTests.PreparationRebindControls
open FormalRV.CompilerArtifactTests.PreparationPhysicalControls
open PreparationExecution

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem actual_repeated_preparation_mass (outcomes : TargetExecution.Pair → Bool)
    (ρ : AddressedPauliMatrix.Density 1) :
    (TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
      FormalRV.CompilerArtifactTests.RepeatPreparation.target.gadgets 128 8
      (CheckedExecution.targetContext {}) FormalRV.CompilerArtifactTests.RepeatPreparation.target.body
      { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes }).map
        (PreparationMass.mass (d := Fin 4)) = .ok (Matrix.trace ρ) :=
  PhysicalPreparation.Evidence.mass_preserved (logicalWidth := 1)
    receipt logical services observations evidence outcomes ρ

theorem normalized_repeated_preparation_mass (outcomes : TargetExecution.Pair → Bool)
    (ρ : AddressedPauliMatrix.Density 1) (hρ : Matrix.trace ρ = 1) :
    (TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
      FormalRV.CompilerArtifactTests.RepeatPreparation.target.gadgets 128 8
      (CheckedExecution.targetContext {}) FormalRV.CompilerArtifactTests.RepeatPreparation.target.body
      { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes }).map
        (PreparationMass.mass (d := Fin 4)) = .ok 1 := by
  rw [actual_repeated_preparation_mass, hρ]

/-- A doubled service has four times the physical mass before any observation is applied. -/
theorem scaled_delivery_mass (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    PreparationMass.mass (d := Fin 2)
      [⟨PreparationTraceControls.bad.targetChannel ρ, fun _ ↦ false⟩] =
        4 * Matrix.trace ρ := by
  simpa only [PreparationMass.mass, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] using PreparationTraceControls.bad_trace_quadruples ρ

#verify_clean actual_repeated_preparation_mass
#verify_clean normalized_repeated_preparation_mass
#verify_clean scaled_delivery_mass

end FormalRV.Examples.CompilerExport.PreparationMassControls
