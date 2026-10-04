import FormalRV.Compile.Register.CursorRegisterActions
import FormalRV.Examples.CompilerExport.SparseCursorControls

/-! The sparse source cursor uses the actual noncontiguous physical register, including its
ambient spectator. Quantum assertions quantify over arbitrary inputs and output branches. -/
namespace FormalRV.CompilerArtifactTests.CursorRegisterControls

open FormalRV.Compile InventoryLayoutControls
open scoped ComplexOrder

abbrev cursor := SparseCursorControls.receipt
abbrev block := GeneratedObservationControls.codeReceipt

theorem support_unchanged :
    (PartialLogicalLayout.support (CursorRegister.mapping (width := 4) cursor)).length = 2 := by
  rw [CursorRegister.support]
  exact SparseCursorControls.sparse_uses_two_slots

theorem initial_in_actual_code
    (ρ : AddressedPauliMatrix.Density
      (PartialLogicalLayout.support (CursorRegister.mapping (width := 4) cursor)).length) :
    AddressedExecution.GlobalSpace code 4 reversePlace inventory
      (EncodingIsometry.encodeDensity (CursorRegister.initial cursor physical_accepted block) ρ) :=
  CursorRegister.initial_globalSpace cursor physical_accepted block ρ

theorem source_nine_is_latest (branch : Fin
    (CursorRegister.observation cursor physical_accepted block).count) :
    (CursorRegister.observation cursor physical_accepted block).operator branch *
        PreparationOutput.physical code 4 reversePlace ("LogicalAncilla", 2, 0) .y =
      FormalRV.PauliRotation.axisMat 10 [⟨9, .y⟩] *
        (CursorRegister.observation cursor physical_accepted block).operator branch :=
  CursorRegisterActions.action cursor physical_accepted block ⟨9, by decide +kernel⟩
    ("LogicalAncilla", 2, 0) (by decide +kernel) .y branch

theorem output_trace (ρ : AddressedPauliMatrix.Density 4)
    (h : AddressedExecution.GlobalSpace code 4 reversePlace inventory ρ) :
    Matrix.trace ((CursorRegister.observation cursor physical_accepted block).run ρ) =
      Matrix.trace ρ := CursorRegister.trace cursor physical_accepted block ρ h

theorem output_positive (ρ : AddressedPauliMatrix.Density 4) (h : ρ.PosSemidef) :
    ((CursorRegister.observation cursor physical_accepted block).run ρ).PosSemidef :=
  CursorRegister.positive cursor physical_accepted block ρ h

#verify_clean support_unchanged
#verify_clean initial_in_actual_code
#verify_clean source_nine_is_latest
#verify_clean output_trace
#verify_clean output_positive

end FormalRV.CompilerArtifactTests.CursorRegisterControls
