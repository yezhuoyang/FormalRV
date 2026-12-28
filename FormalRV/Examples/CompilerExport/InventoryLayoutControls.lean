import FormalRV.Compile.Register.Inventory.InventoryLogicalLayout
import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout
import FormalRV.Compile.Register.Inventory.InventoryRegister
import FormalRV.Examples.CompilerExport.GeneratedObservationControls

/-! Address-level regressions for generated whole-register evidence. These controls include
reordered blocks, a nonzero logical slot, rebinding, a missing source port, and physical aliases. -/
namespace FormalRV.CompilerArtifactTests.InventoryLayoutControls

open FormalRV.Compile
open TranslationValidation AddressedPauliMatrix

def inventory : List GroundFactor :=
  [("LogicalAncilla", 7, 0, .x), ("LogicData", 0, 0, .x), ("LogicalAncilla", 2, 0, .x)]

theorem block_order : addresses inventory =
    [("LogicalAncilla", 7), ("LogicData", 0), ("LogicalAncilla", 2)] := by decide +kernel

theorem second_logical_slot :
    InventoryLogicalLayout.coordinate 2 inventory ("LogicData", 0, 1) =
      some ⟨3, by decide +kernel⟩ := by decide +kernel

theorem missing_block_refused :
    InventoryLogicalLayout.coordinate 2 inventory ("LogicalAncilla", 9, 0) = none := by
  decide +kernel

theorem bad_slot_refused :
    InventoryLogicalLayout.coordinate 2 inventory ("LogicData", 0, 2) = none := by decide +kernel

abbrev code := GuardedOverwriteModel.code

def ports (block : Nat) : PreparationExecution.Ports :=
  { addressing.ancilla := fun i ↦ if i = 0 then some ("LogicalAncilla", block, 0) else none }

theorem inventory_binding : InventoryLogicalLayout.resolve code 0 inventory (ports 7) 0 =
    some ⟨0, by decide +kernel⟩ := by
  decide +kernel

theorem newest_binding : InventoryLogicalLayout.resolve code 0 inventory (ports 2) 0 =
    some ⟨2, by decide +kernel⟩ := by
  decide +kernel

theorem unresolved_port_refused :
    (InventoryLogicalLayout.generate code 0 2 inventory (ports 7)).isSome = false := by
  decide +kernel

theorem active_port_accepted :
    (InventoryLogicalLayout.generate code 0 1 inventory (ports 7)).isSome = true := by
  decide +kernel

def reversePlace : Placement := fun address _ ↦
  if address = ("LogicalAncilla", 7) then 3
  else if address = ("LogicData", 0) then 1 else 0

theorem physical_accepted : layoutValid 4 1 reversePlace inventory = true := by decide +kernel

theorem exact_permutation :
    ((InventoryPhysicalLayout.generate 4 1 reversePlace inventory physical_accepted).val
      ((InventoryPhysicalLayout.blockWires 1 3 (2, 0)).castAdd 1)).val = 0 :=
  InventoryPhysicalLayout.generated_wire 4 1 reversePlace inventory physical_accepted
    ⟨2, by decide +kernel⟩ 0

theorem physical_alias_refused :
    layoutValid 4 1 (fun _ _ ↦ 1) inventory = false := by decide +kernel

theorem physical_bounds_refused :
    layoutValid 3 1 reversePlace inventory = false := by decide +kernel

def logicalReceipt := (InventoryLogicalLayout.generate code 0 1 inventory (ports 7)).get
  active_port_accepted

theorem placed_initial_recovers (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (InventoryRegister.observation logicalReceipt physical_accepted
      GeneratedObservationControls.codeReceipt).run
        (EncodingIsometry.encodeDensity (InventoryRegister.initial logicalReceipt physical_accepted
          GeneratedObservationControls.codeReceipt) ρ) = ρ :=
  InventoryRegister.initial_recovers logicalReceipt physical_accepted
    GeneratedObservationControls.codeReceipt ρ

#verify_clean block_order
#verify_clean second_logical_slot
#verify_clean missing_block_refused
#verify_clean bad_slot_refused
#verify_clean inventory_binding
#verify_clean newest_binding
#verify_clean unresolved_port_refused
#verify_clean active_port_accepted
#verify_clean exact_permutation
#verify_clean physical_alias_refused
#verify_clean physical_bounds_refused
#verify_clean placed_initial_recovers

end FormalRV.CompilerArtifactTests.InventoryLayoutControls
