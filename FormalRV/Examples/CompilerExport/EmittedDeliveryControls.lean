import FormalRV.Compile.Register.EmittedSignedDelivery
import FormalRV.Compile.Register.InventoryResourceSelection
import FormalRV.Examples.CompilerExport.InventoryLayoutControls

/-! Emitted bands determine service wires, including noncontiguous joint CCZ resources.
Incorrect lengths, missing blocks, aliases and out-of-bounds wires are rejected. -/
namespace FormalRV.CompilerArtifactTests.EmittedDeliveryControls

open FormalRV.Compile InventoryLayoutControls

theorem t_band : PreparationDeliveryLayout.check code 4 reversePlace inventory
    .tState "LogicalAncilla" (7, 8) = true := by decide +kernel

theorem wrong_end : PreparationDeliveryLayout.check code 4 reversePlace inventory
    .tState "LogicalAncilla" (7, 9) = false := by decide +kernel

theorem missing_block : PreparationDeliveryLayout.check code 4 reversePlace inventory
    .tState "LogicalAncilla" (8, 9) = false := by decide +kernel

theorem out_of_bounds : PreparationDeliveryLayout.check code 3 reversePlace inventory
    .tState "LogicalAncilla" (7, 8) = false := by decide +kernel

def jointInventory : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 7, 0, .x), ("LogicalAncilla", 8, 0, .x), ("LogicalAncilla", 9, 0, .x)]

def jointPlace : AddressedPauliMatrix.Placement := fun address _ ↦
  if address.2 = 7 then 3 else if address.2 = 8 then 1 else 0

theorem joint_band : PreparationDeliveryLayout.check code 4 jointPlace jointInventory
    .cczState "LogicalAncilla" (7, 10) = true := by decide +kernel

theorem joint_wires : PreparationDeliveryLayout.selected code jointPlace
    .cczState "LogicalAncilla" (7, 10) = [3, 1, 0] := by decide +kernel

theorem joint_alias : PreparationDeliveryLayout.check code 4 (fun _ _ ↦ 1) jointInventory
    .cczState "LogicalAncilla" (7, 10) = false := by decide +kernel

theorem joint_exact_bits (i : Fin (2 ^ 4))
    (j : Fin (code.n * PreparationExecution.arity .cczState)) :
    finFunctionFinEquiv.symm
        ((finCongr (CanonicalDelivery.physicalCard_eq code.n .cczState)).symm
          ((EmittedSignedDelivery.carrier joint_band
            GeneratedObservationControls.codeReceipt).partition i).2) j =
      finFunctionFinEquiv.symm i (EmittedSignedDelivery.wire joint_band j) :=
  EmittedSignedDelivery.selected_bit joint_band GeneratedObservationControls.codeReceipt i j

theorem joint_trace (ρ : AddressedPauliMatrix.Density 4) :
    Matrix.trace ((EmittedSignedDelivery.carrier joint_band
      GeneratedObservationControls.codeReceipt).targetChannel ρ) = Matrix.trace ρ :=
  EmittedSignedDelivery.trace joint_band GeneratedObservationControls.codeReceipt ρ

def reorderedInventory : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 8, 0, .x), ("LogicData", 0, 0, .x),
    ("LogicalAncilla", 7, 0, .x), ("LogicalAncilla", 9, 0, .x)]

theorem reordered_band : PreparationDeliveryLayout.check code 4 jointPlace reorderedInventory
    .cczState "LogicalAncilla" (7, 10) = true := by decide +kernel

theorem resource_block_order :
    (List.finRange 3).map (fun i ↦ (InventoryResourceSelection.block reordered_band i).val) =
      [2, 0, 3] := by decide +kernel

theorem generated_second_block :
    ((InventoryResourceSelection.permutation reordered_band).permutation
      ((⟨1, by decide +kernel⟩ : Fin 3).castAdd 1)).val = 0 :=
  InventoryResourceSelection.selected_block reordered_band ⟨1, by decide +kernel⟩

theorem reordered_encoder_factorization :
    (BlockEncoding.repeated GeneratedObservationControls.codeReceipt.block (3 + 1)).matrix.submatrix
        (BlockFamilyPermutation.isolate (Fin 2) 3 1
          (InventoryResourceSelection.permutation reordered_band).permutation)
        (BlockFamilyPermutation.isolate (Fin 2) 3 1
          (InventoryResourceSelection.permutation reordered_band).permutation) =
      Matrix.kronecker
        (BlockEncoding.repeated GeneratedObservationControls.codeReceipt.block 3).matrix
        (BlockEncoding.repeated GeneratedObservationControls.codeReceipt.block 1).matrix :=
  BlockFamilyPermutation.matrix_isolate GeneratedObservationControls.codeReceipt.block 3 1 _

#verify_clean t_band
#verify_clean wrong_end
#verify_clean missing_block
#verify_clean out_of_bounds
#verify_clean joint_band
#verify_clean joint_wires
#verify_clean joint_alias
#verify_clean joint_exact_bits
#verify_clean joint_trace
#verify_clean reordered_band
#verify_clean resource_block_order
#verify_clean generated_second_block
#verify_clean reordered_encoder_factorization

end FormalRV.CompilerArtifactTests.EmittedDeliveryControls
