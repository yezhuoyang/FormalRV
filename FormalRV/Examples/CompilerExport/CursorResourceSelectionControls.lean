import FormalRV.Compile.Register.Cursor.CursorResourceSelection
import FormalRV.Examples.CompilerExport.InventoryResourceChartControls

/-! A common register includes a sparse source, every logical slot of a high-rate CCZ
resource, and the remaining spectators. No quantum selection or disjointness equation is
supplied. -/
namespace FormalRV.CompilerArtifactTests.CursorResourceSelectionControls

open FormalRV.Compile InventoryResourceChartControls

set_option maxRecDepth 4000
set_option maxHeartbeats 100000

def ports : PreparationExecution.Ports :=
  { addressing := { dataFamily := "LogicData" }, family := "LogicalAncilla", next := 7 }

def cursor : CursorLogicalLayout.Certificate code 2 10 inventory ports :=
  (CursorLogicalLayout.generate code 2 10 inventory ports).toOption.get
  (by decide +kernel)

theorem fresh : CursorFreshness.Valid ports := by
  refine ⟨by decide +kernel, ?_⟩
  intro _ _ h
  cases h

def master := CursorResourceSelection.master
  (code := code) (width := 9) (place := place) (inventory := inventory)
  (species := .cczState) (ports := ports) band cursor fresh 1

theorem resource_order : (List.finRange 6).map (fun i ↦
    CursorResourceSelection.resourceWire (species := .cczState) band cursor fresh 1 i) =
      [4, 5, 0, 1, 6, 7] := by
  calc
    _ = (List.finRange 6).map (fun i ↦ (CursorResourceSelection.ordered
        (code := code) (width := 9) (place := place) (inventory := inventory)
        (species := .cczState) (family := "LogicalAncilla") (band := (7, 10)) band i).val) := by
      exact List.map_congr_left (fun i _ ↦
        CursorResourceSelection.resourceWire_eq
          (code := code) (width := 9) (place := place) (inventory := inventory)
          (species := .cczState) (ports := ports) band cursor fresh 1 i)
    _ = _ := by decide +kernel

theorem data_order : (List.finRange 2).map (fun i ↦
    CursorResourceSelection.sourceWire (species := .cczState) band cursor fresh 1 (i.castAdd 8)) =
      [2, 3] := by
  calc
    _ = (List.finRange 2).map (fun i ↦
        (PartialLogicalShadow.selection
          (CursorResourceSelection.mapping cursor 1) (i.castAdd 8)).val) := by
      exact List.map_congr_left (fun i _ ↦
        CursorResourceSelection.sourceWire_eq
          (code := code) (width := 9) (place := place) (inventory := inventory)
          (species := .cczState) (ports := ports) band cursor fresh 1 (i.castAdd 8))
    _ = _ := by decide +kernel

theorem source_hole :
    CursorResourceSelection.sourceWire (species := .cczState) band cursor fresh 1 9 = 18 := by
  calc
    _ = (PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor 1) 9).val :=
      CursorResourceSelection.sourceWire_eq
        (code := code) (width := 9) (place := place) (inventory := inventory)
        (species := .cczState) (ports := ports) band cursor fresh 1 9
    _ = _ := by decide +kernel

#verify_clean cursor
#verify_clean fresh
#verify_clean master
#verify_clean resource_order
#verify_clean data_order
#verify_clean source_hole

end FormalRV.CompilerArtifactTests.CursorResourceSelectionControls
