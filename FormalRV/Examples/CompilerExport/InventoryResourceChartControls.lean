import FormalRV.Compile.Register.Inventory.InventorySignedDelivery
import FormalRV.Examples.CompilerExport.PreparationIsolationControls

/-! A two-logical-qubit code, reordered inventory, noncontiguous CCZ wires and an ambient
spectator. The complete signed service proof includes explicit unused-slot preparation. -/
namespace FormalRV.CompilerArtifactTests.InventoryResourceChartControls

open FormalRV.Compile
open scoped Matrix ComplexOrder

def code := PreparationIsolationControls.code

def inventory : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 8, 0, .x), ("LogicData", 0, 0, .x),
    ("LogicalAncilla", 7, 0, .x), ("LogicalAncilla", 9, 0, .x)]

def place : AddressedPauliMatrix.Placement := fun address slot ↦
  (if address.1 = "LogicData" then 4 else if address.2 = 7 then 6
    else if address.2 = 8 then 2 else 0) + slot

theorem layout : AddressedPauliMatrix.layoutValid 9 code.n place inventory = true := by
  decide +kernel

theorem band : PreparationDeliveryLayout.check code 9 place inventory
    .cczState "LogicalAncilla" (7, 10) = true := by decide +kernel

def receipt := (LogicalEncoderSearch.generate code).toOption.get (by decide +kernel)

theorem wire_order : (List.finRange 3).flatMap (fun i ↦ (List.finRange 2).map
    (fun slot ↦ (InventoryResourceBits.wire band layout i slot).val)) = [6, 7, 2, 3, 0, 1] := by
  decide +kernel

theorem physical_spectator_alias_refused : AddressedPauliMatrix.layoutValid 9 code.n
    (fun address slot ↦ if address.1 = "LogicData" then slot else place address slot)
      inventory = false := by decide +kernel

theorem unused_slots_explicit (j : Fin 8) :
    EncodedResourceReset.prepared (SignedResourceChart.zero 2 .cczState)
      (PreparationExecution.ket .cczState) ((1, (0, 0)), j) = 0 := by
  change (if ((1, (0, 0)) : Fin 2 × (Fin 2 × Fin 2)) = (0, (0, 0)) then
    PreparationExecution.ket .cczState j else 0) = 0
  rw [ite_eq_right (by decide +kernel)]

theorem reset_through_full_encoder (ρ : AddressedPauliMatrix.Density 9) :
    (InventorySignedDelivery.carrier band layout receipt).targetChannel
        (EncodingIsometry.encodeDensity
          (InventoryPhysicalLayout.full 9 2 2 place inventory layout receipt.block).matrix ρ) =
      EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full 9 2 2 place inventory layout receipt.block).matrix
        (EncodedBlockReset.resetAlong (InventorySignedDelivery.logicalPartition band)
          (EncodedResourceReset.prepared (SignedResourceChart.zero 2 .cczState)
            (PreparationExecution.ket .cczState)) ρ) :=
  InventorySignedDelivery.encoded band layout receipt ρ

theorem output_trace (ρ : AddressedPauliMatrix.Density 9) :
    Matrix.trace ((InventorySignedDelivery.carrier band layout receipt).targetChannel ρ) =
      Matrix.trace ρ := InventorySignedDelivery.trace band layout receipt ρ

theorem output_positive (ρ : AddressedPauliMatrix.Density 9) (hρ : ρ.PosSemidef) :
    ((InventorySignedDelivery.carrier band layout receipt).targetChannel ρ).PosSemidef :=
  InventorySignedDelivery.positive band layout receipt ρ hρ

#verify_clean layout
#verify_clean band
#verify_clean receipt
#verify_clean wire_order
#verify_clean physical_spectator_alias_refused
#verify_clean unused_slots_explicit
#verify_clean reset_through_full_encoder
#verify_clean output_trace
#verify_clean output_positive

end FormalRV.CompilerArtifactTests.InventoryResourceChartControls
