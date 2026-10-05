import FormalRV.Compile.Code.CodeRankAddressed
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Distinct-block rank controls distinguish three logical factors from two parent blocks. -/

namespace FormalRV.Examples.CompilerExport.CodeRankAddressedControls

open FormalRV.Compile
open CodeRankCertificate CodeRankAddressed
open CodeRankControls

def factors : List TranslationValidation.GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicData", 0, 1, .z), ("LogicData", 1, 0, .x)]

theorem two_distinct_parents : (AddressedPauliMatrix.addresses factors).length = 2 := by decide

theorem three_factors_rank_eight :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (blockRows (Blocks factors) CodeInterpretation.lp2))) = 8 := by
  simpa [two_distinct_parents, lp2Witness] using
    addressed_parent_rank lp2Witness lp2Certificate.valid factors

def target : Blocks factors → BinaryVector 6 := fun b ↦
  if b.val = 0 then supportVector 6 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1]) else 0

def dual : Blocks factors → BinaryVector 6 := fun b ↦
  if b.val = 0 then supportVector 6 (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 2, 4]) else 0

theorem separated : CodeRankAddressed.separates (Blocks factors) lp2Witness target dual = true :=
  by decide

theorem merged_rank_ten :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (blockRows (Blocks factors) CodeInterpretation.lp2)
        target))) = 10 := by
  simpa [two_distinct_parents, lp2Witness] using
    merged_block_rank (Blocks factors) lp2Witness lp2Certificate.valid target dual separated

theorem merged_logical_count_three :
    2 * CodeInterpretation.lp2.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (blockRows (Blocks factors) CodeInterpretation.lp2)
        target))) = 3 := by
  simpa [two_distinct_parents, CodeInterpretation.lp2] using
    addressed_merged_logical_count lp2Certificate factors target dual separated

def shifted : Fin 12 → Fin 20 := fun i ↦ ⟨i.val + 3, by omega⟩

theorem shifted_injection_checked : decide (Function.Injective shifted) = true := by decide
theorem shifted_supports_injective : Function.Injective (coordinatePush shifted) :=
  coordinatePush_injective shifted shifted_injection_checked
theorem aliased_coordinates_refused :
    decide (Function.Injective (fun _ : Fin 12 ↦ (0 : Fin 20))) = false := by decide

#verify_clean two_distinct_parents
#verify_clean three_factors_rank_eight
#verify_clean separated
#verify_clean merged_rank_ten
#verify_clean merged_logical_count_three
#verify_clean shifted_injection_checked
#verify_clean shifted_supports_injective
#verify_clean aliased_coordinates_refused

end FormalRV.Examples.CompilerExport.CodeRankAddressedControls
