import FormalRV.Compile.Register.CursorOrdinaryReplay
import FormalRV.Examples.CompilerExport.CursorRegisterControls

/-! The replay law uses generated quantum observations for a two-factor sparse source frame.
The reservation counter is deliberately unrelated to the active physical block addresses. -/
namespace FormalRV.CompilerArtifactTests.CursorReplayControls

open FormalRV.Compile FormalRV.QParamPPM InventoryLayoutControls

def before : GuardedPreparationCursor.Cursor :=
  { reserved := 77, addressing := SparseCursorControls.sparsePorts.addressing }

def receipt := (CursorLogicalLayout.generate code 0 10 inventory before.ports).toOption.get
  (by decide +kernel)

def factors : List PFactorS := [⟨.lit 9, .y, .anc⟩, ⟨.lit 0, .z, .anc⟩]
def targetFactors : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 2, 0, .y), ("LogicalAncilla", 7, 0, .z)]

def program : SourceExecution.Action := .leaf GuardedOverwriteModel.ctx (.frameP factors)

theorem matched : ExecutionMatch.Atom code [] before.addressing before.records program
    (.frame targetFactors) before.records := .frame (by decide +kernel)

theorem source_bounds : CanonicalPreparation.check 0 10 program = true := by decide +kernel

theorem quantum_checked : AddressedExecution.checkExecutionAction code 4 reversePlace inventory
    (.frame targetFactors) = true := by decide +kernel

theorem generated_replay (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (AddressedPauliMatrix.Density 4)) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 10)
      (GuardedObservation.observe
        (CursorObservationFamily.generate code 0 10 4 reversePlace inventory physical_accepted
          GeneratedObservationControls.codeReceipt) initial)
      (DynamicPreparationSimulation.AtCursor
        (AddressedExecution.GlobalSpace code 4 reversePlace inventory) before)
      (DynamicPreparationSimulation.AtCursor
        (AddressedExecution.GlobalSpace code 4 reversePlace inventory) before) program
      (DynamicReplay.tracked
        (TargetExecution.densityLeaf (AddressedExecution.model 4 reversePlace) code delivery)
          program (.frame targetFactors)) :=
  CursorOrdinaryReplay.correct receipt physical_accepted GeneratedObservationControls.codeReceipt
    matched source_bounds quantum_checked initial delivery

#verify_clean matched
#verify_clean source_bounds
#verify_clean quantum_checked
#verify_clean generated_replay

end FormalRV.CompilerArtifactTests.CursorReplayControls
