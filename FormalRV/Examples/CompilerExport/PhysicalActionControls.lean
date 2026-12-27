import FormalRV.Compile.FileCertificate.PhysicalFileCoverage
import FormalRV.Examples.CompilerExport.TraversalControls
import FormalRV.Examples.CompilerExport.GeneralCodeEncoding

/-! Apply general physical-action completeness to actual exported code declarations.
The controls exercise shared parents, signed mixed stabilizers, logical Y, and refusals. -/
namespace FormalRV.CompilerExportTests.PhysicalActionControls

open FormalRV.Compile TranslationValidation AddressedPauliMatrix
open TraversalControls
open FormalRV.CompilerArtifactTests

theorem shared_parent_yz : AddressedExecution.checkAction highRate 12 deliveryPlace deliveryBlocks
    [("LogicalAncilla", 0, 0, .y), ("LogicalAncilla", 0, 1, .z)] = true := by
  apply AddressedActionComplete.checked highRate (by decide +kernel) delivery_layout
  · decide
  · decide
  · decide

theorem separate_parent_xy : AddressedExecution.checkAction highRate 12 deliveryPlace deliveryBlocks
    [("LogicalAncilla", 0, 0, .x), ("LogicalAncilla", 2, 0, .y)] = true := by
  apply AddressedActionComplete.checked highRate (by decide +kernel) delivery_layout
  · decide
  · decide
  · decide

theorem duplicate_axis_allowed : AddressedExecution.checkAction highRate 12
    deliveryPlace deliveryBlocks
    [("LogicalAncilla", 0, 0, .y), ("LogicalAncilla", 0, 0, .y)] = true := by
  apply AddressedActionComplete.checked highRate (by decide +kernel) delivery_layout
  · decide
  · decide
  · decide

theorem five_qubit_layout : VirtualLayout.Valid 5 GeneralCodeEncoding.code.n
    GeneralCodeEncoding.place GeneralCodeEncoding.inventory := by
  constructor
  · intro a ha i hi
    exact hi
  · intro a ha b hb i hi j hj equal
    have aa : a = ("LogicData", 0) := by
      simpa [GeneralCodeEncoding.inventory, addresses, address] using! ha
    have bb : b = ("LogicData", 0) := by
      simpa [GeneralCodeEncoding.inventory, addresses, address] using! hb
    exact ⟨aa.trans bb.symm, equal⟩

theorem mixed_code_every_axis (kind : FormalRV.PPM.Prog.PKind) :
    AddressedExecution.checkAction GeneralCodeEncoding.code 5 GeneralCodeEncoding.place
      GeneralCodeEncoding.inventory [("LogicData", 0, 0, kind)] = true := by
  apply AddressedActionComplete.checked GeneralCodeEncoding.code
    CodeInterpretation.five_qubit_checked five_qubit_layout
  · simp [GeneralCodeEncoding.code, CodeInterpretation.fiveQubit]
  · simp [addresses, address, GeneralCodeEncoding.inventory]
  · simp

theorem incompatible_axes_refused : AddressedExecution.checkAction highRate 12
    deliveryPlace deliveryBlocks
    [("LogicalAncilla", 0, 0, .x), ("LogicalAncilla", 0, 0, .z)] = false := by decide +kernel

theorem missing_logical_refused : AddressedExecution.checkAction highRate 12
    deliveryPlace deliveryBlocks [("LogicalAncilla", 0, 2, .y)] = false := by decide +kernel

theorem aliased_blocks_refused : AddressedExecution.checkAction highRate 12
    (fun _ i ↦ i) deliveryBlocks [("LogicalAncilla", 0, 0, .y)] = false := by decide +kernel

#verify_clean shared_parent_yz
#verify_clean separate_parent_xy
#verify_clean duplicate_axis_allowed
#verify_clean five_qubit_layout
#verify_clean mixed_code_every_axis
#verify_clean incompatible_axes_refused
#verify_clean missing_logical_refused
#verify_clean aliased_blocks_refused

end FormalRV.CompilerExportTests.PhysicalActionControls
