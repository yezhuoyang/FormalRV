import FormalRV.Compile.Code.CodeRankPlaced
import FormalRV.Examples.CompilerExport.CodeRankAddressedControls

/-! Actual dense parent supports under a nonzero-offset virtual placement. -/

namespace FormalRV.Examples.CompilerExport.CodeRankPlacedControls

open FormalRV.Compile
open FormalRV.Framework.PauliSem
open CodeInterpretation CodeRankCertificate CodeRankPlaced AddressedPauliMatrix
open CodeRankControls
open CodeRankAddressedControls (factors)

set_option maxRecDepth 10000

def place : Placement := fun a i ↦ 1 + a.2 * 6 + i

def coordinates : CoordinateMap lp2 14 factors := fun i ↦
  ⟨((if i.2.val < 6 then 0 else 14) +
    place (addresses factors)[i.1] (i.2.val % 6)) % 28, Nat.mod_lt _ (by decide)⟩

theorem actual_layout_checked : layoutValid 14 6 place factors = true := by decide +kernel
theorem actual_placement_checked : checkPlacement lp2 14 place factors coordinates = true := by
  decide +kernel

def placement : PlacementCertificate lp2 14 place factors :=
  ⟨coordinates, actual_placement_checked⟩

def physicalFactors : List PauliString :=
  [ambient 14 6 (place ("LogicData", 0)) (denseOper 6 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 2, 4])),
   ambient 14 6 (place ("LogicData", 0)) (denseOper 6 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1])),
   ambient 14 6 (place ("LogicData", 1)) (denseOper 6 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1]))]

theorem actual_factors_interpreted : interpret lp2 14 place factors =
    some ⟨physicalFactors, parentPaulis lp2 14 place factors⟩ := by decide +kernel

def target : BinaryVector 14 :=
  pauliVector 14 (physicalFactors.foldl PauliString.mul (PauliString.identity 14))

def dual : BinaryVector 14 := supportVector 14 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [7, 9, 11])

theorem actual_target_separated : separatesParent lp2 14 place factors target dual = true := by
  decide +kernel

theorem actual_parents_rank_eight :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (parentRows lp2 14 place factors))) = 8 :=
  placement.rank lp2Witness lp2Certificate.valid

theorem actual_merge_rank_ten :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (parentRows lp2 14 place factors) target))) = 10 :=
  placement.merged_rank lp2Witness lp2Certificate.valid target dual actual_target_separated

theorem actual_merge_preserves_three_logicals :
    13 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (parentRows lp2 14 place factors) target))) = 3 :=
  placement.merged_logical_count lp2Certificate target dual actual_target_separated

theorem aliasing_refused : checkPlacement lp2 14 place factors (fun _ ↦ 0) = false := by
  decide +kernel

theorem wrong_support_placement_refused :
    checkPlacement lp2 14 place factors (fun i ↦ ⟨((coordinates i).val + 1) % 28,
      Nat.mod_lt _ (by decide)⟩) = false := by decide +kernel

#verify_clean actual_layout_checked
#verify_clean actual_placement_checked
#verify_clean actual_factors_interpreted
#verify_clean actual_target_separated
#verify_clean actual_parents_rank_eight
#verify_clean actual_merge_rank_ten
#verify_clean actual_merge_preserves_three_logicals
#verify_clean aliasing_refused
#verify_clean wrong_support_placement_refused

end FormalRV.Examples.CompilerExport.CodeRankPlacedControls
