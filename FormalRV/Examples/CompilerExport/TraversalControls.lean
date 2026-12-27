import FormalRV.Examples.CompilerExport.SharedParentFixture
import FormalRV.Examples.CompilerExport.CallReturnQuantum
import FormalRV.Compile.Register.InitialLogicalLayout
import FormalRV.Compile.Register.VirtualLayout
import FormalRV.Compile.Register.PreparationLayoutComplete
import FormalRV.Compile.Register.FlatAncillaLayout

/-! Actual code declarations exercise generic initial-coordinate and physical-layout proofs.
In the [[4,2,2]] fixture, two logical wires in one parent block remain distinct coordinates. -/
namespace FormalRV.CompilerExportTests.TraversalControls

open FormalRV.Compile TranslationValidation AddressedPauliMatrix
open FormalRV.QParamQEC.Syntax (CodeBlock)

def highRate : CodeBlock := SharedParentFixture.target.codes[0]
def dataBlocks : List GroundFactor := [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z)]

def initial (sourceWidth : Nat) :
    CursorLogicalLayout.Certificate highRate 4 sourceWidth dataBlocks {} :=
  InitialLogicalLayout.certificate highRate 4 sourceWidth dataBlocks {} rfl (by decide) (by
    intro i hi
    interval_cases i <;> decide)

theorem same_parent_distinct_logicals :
    CursorLogicalLayout.resolve highRate 4 dataBlocks {} 0 = .ok (some ⟨0, by decide⟩) ∧
      CursorLogicalLayout.resolve highRate 4 dataBlocks {} 1 = .ok (some ⟨1, by decide⟩) := by
  constructor <;> rfl

theorem next_parent :
    CursorLogicalLayout.resolve highRate 4 dataBlocks {} 2 = .ok (some ⟨2, by decide⟩) := rfl

theorem unallocated_ancilla (i : Nat) :
    CursorLogicalLayout.resolve highRate 4 dataBlocks {} (4 + i) = .ok none := by
  apply (CursorLogicalLayout.resolve_unbound _ _ _ _ _).mpr
  exact PreparationOutput.resolve_ancilla highRate 4 {} i

theorem missing_parent_refused :
    CursorLogicalLayout.resolve highRate 4 [("LogicData", 0, 0, .z)] {} 2 =
      .error "cursor layout: bound port has no valid inventory coordinate" := rfl

theorem actual_virtual_layout : VirtualLayout.Valid 5 CallReturnFixture.target.codes[0].n
    CallReturnQuantum.place CallReturnQuantum.inventory := by
  constructor <;>
    simp [CallReturnQuantum.inventory, CallReturnQuantum.place, CallReturnFixture.target,
      addresses, address, Nat.lt_one_iff]

def deliveryBlocks := FlatAncillaLayout.inventory "LogicalAncilla" 3

def deliveryPlace : Placement := fun a i ↦ 4 * a.2 + i

theorem delivery_layout : VirtualLayout.Valid 12 highRate.n deliveryPlace deliveryBlocks := by
  constructor
  · intro a ha i hi
    have bounded := (FlatAncillaLayout.member "LogicalAncilla" 3 a).mp ha
    change i < 4 at hi
    change 4 * a.2 + i < 12
    omega
  · intro a ha b hb i hi j hj equal
    have aa := (FlatAncillaLayout.member "LogicalAncilla" 3 a).mp ha
    have bb := (FlatAncillaLayout.member "LogicalAncilla" 3 b).mp hb
    change i < 4 at hi
    change j < 4 at hj
    change 4 * a.2 + i = 4 * b.2 + j at equal
    exact ⟨Prod.ext (aa.1.trans bb.1.symm) (by omega), by omega⟩

theorem ccz_delivery : PreparationDeliveryLayout.check highRate 12 deliveryPlace deliveryBlocks
    .cczState "LogicalAncilla" (0, 3) = true := by
  apply PreparationLayoutComplete.checked highRate delivery_layout .cczState
    "LogicalAncilla" (0, 3) (by decide) (by decide) rfl
  intro block hb
  exact (FlatAncillaLayout.member "LogicalAncilla" 3 _).mpr ⟨rfl, by simpa using! hb⟩

theorem ccz_twelve_wires : PreparationDeliveryLayout.selected highRate deliveryPlace .cczState
    "LogicalAncilla" (0, 3) = List.range 12 := by decide +kernel

theorem ccz_truncated_band_refused :
    PreparationDeliveryLayout.check highRate 12 deliveryPlace deliveryBlocks
      .cczState "LogicalAncilla" (0, 1) = false := by decide +kernel

theorem ccz_missing_block_refused :
    PreparationDeliveryLayout.check highRate 12 deliveryPlace
      (FlatAncillaLayout.inventory "LogicalAncilla" 2)
      .cczState "LogicalAncilla" (0, 3) = false := by decide +kernel

theorem ccz_aliased_wires_refused :
    PreparationDeliveryLayout.check highRate 12 (fun _ _ ↦ 0) deliveryBlocks
      .cczState "LogicalAncilla" (0, 3) = false := by decide +kernel

#verify_clean initial
#verify_clean same_parent_distinct_logicals
#verify_clean next_parent
#verify_clean unallocated_ancilla
#verify_clean missing_parent_refused
#verify_clean actual_virtual_layout
#verify_clean delivery_layout
#verify_clean ccz_delivery
#verify_clean ccz_twelve_wires
#verify_clean ccz_truncated_band_refused
#verify_clean ccz_missing_block_refused
#verify_clean ccz_aliased_wires_refused

end FormalRV.CompilerExportTests.TraversalControls
