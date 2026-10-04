import FormalRV.Compile.Preparation.PreparationPositivity
import FormalRV.Examples.CompilerExport.PreparationPhysicalControls

/-! Positive physical branches and ordinary event probabilities for the real T/Y overwrite. -/

namespace FormalRV.Examples.CompilerExport.PreparationPositivityControls

open FormalRV.Compile
open FormalRV.CompilerArtifactTests.PreparationRebindControls
open FormalRV.CompilerArtifactTests.PreparationPhysicalControls
open PreparationExecution
open scoped ComplexOrder

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem actual_repeated_preparation_positive (outcomes : TargetExecution.Pair → Bool)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef)
    (outputs : List (TargetExecution.State (Matrix (Fin 4) (Fin 4) ℂ)))
    (h : TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
      FormalRV.CompilerArtifactTests.RepeatPreparation.target.gadgets 128 8
      (CheckedExecution.targetContext {}) FormalRV.CompilerArtifactTests.RepeatPreparation.target.body
      { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs) :
    ∀ state ∈ outputs, state.quantum.PosSemidef :=
  PhysicalPreparation.Evidence.output_positive (width := 2) (logicalWidth := 1)
    receipt logical services observations evidence outcomes ρ hρ outputs h

theorem actual_repeated_preparation_event_probability
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (outputs : List (TargetExecution.State (Matrix (Fin 4) (Fin 4) ℂ)))
    (h : TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
      FormalRV.CompilerArtifactTests.RepeatPreparation.target.gadgets 128 8
      (CheckedExecution.targetContext {}) FormalRV.CompilerArtifactTests.RepeatPreparation.target.body
      { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs)
    (event : (FormalRV.QParamPPM.CReg → Nat → Bool) → Bool) :
    0 ≤ ExecutionObservation.eventWeight event
      (outputs.map (ExecutionSimulation.observe finalCursor.records initial)) ∧
      ExecutionObservation.eventWeight event
        (outputs.map (ExecutionSimulation.observe finalCursor.records initial)) ≤ 1 :=
  PhysicalPreparation.Evidence.event_probability (width := 2) (logicalWidth := 1)
    receipt logical services observations evidence initial outcomes ρ hρ ht outputs h event

#verify_clean actual_repeated_preparation_positive
#verify_clean actual_repeated_preparation_event_probability

end FormalRV.Examples.CompilerExport.PreparationPositivityControls
