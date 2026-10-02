import FormalRV.Examples.ExtractionSequence.Nested
import FormalRV.Examples.ExtractionSequence.NestedWide
import FormalRV.Examples.ExtractionSequence.NestedSteane

namespace FormalRV.Examples.ExtractionSequence.LoopControls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open Nested
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def decoder (rounds : FormalRV.QEC.Parametric.IdxExpr) : Prog :=
  .stmt (.decode rounds (some (.cSyn, ⟨.lit 0, .lit 4⟩)))

-- A quantified source-traversal test; this isolated decoder is not a resource certificate.
theorem symbolic_iteration_count (base count : Nat) :
    ExtractionLoops.expand program.env
      (.forRange "i" (.lit base) (.lit (base + count)) (decoder (.var "i"))) =
      some ((List.range count).flatMap (fun offset ↦ [decoder (.lit (base + offset))])) := by
  have composed := ExtractionLoops.range_of_local program.env "i"
    (.lit base) (.lit (base + count)) (decoder (.var "i"))
    (fun value ↦ [decoder (.lit value)]) rfl (by
      intro value _
      simp [decoder, ExtractionLoops.expand, ExtractionLoops.leaf, ExtractionLoops.scalar,
        ExtractionLoops.band, ExtractionLoops.bind, nexpr_eval])
  simpa [ExtractionLoops.iterations, nexpr_eval,
    List.flatMap_map] using composed

theorem shadowing_uses_enclosing_bounds :
    ExtractionLoops.expand (fun _ ↦ 7)
      (.forRange "i" (.var "i") (.add (.var "i") (.lit 2)) (decoder (.var "i"))) =
      some [decoder (.lit 7), decoder (.lit 8)] := by decide +kernel

theorem binder_does_not_escape :
    ExtractionLoops.expand (fun _ ↦ 7)
      (.seq (.forRange "i" (.lit 2) (.lit 4) (decoder (.var "i"))) (decoder (.var "i"))) =
      some [decoder (.lit 2), decoder (.lit 3), decoder (.lit 7)] := by decide +kernel

theorem descending_range_is_empty :
    ExtractionLoops.expand program.env (.forRange "i" (.lit 5) (.lit 3) qecSource.body) =
      some [] := by decide +kernel

theorem scalar_path_refuses_table_bounds :
    ExtractionLoops.expand program.env
      (.forRange "i" (.lit 0) (.arr "sizes" (.lit 0)) qecSource.body) = none := by
  decide +kernel

theorem scalar_path_refuses_table_rounds :
    ExtractionLoops.expand program.env (decoder (.arr "sizes" (.lit 0))) = none := by
  decide +kernel

theorem source_calls_are_not_erased :
    ExtractionLoops.expand program.env (.seq qecSource.body (.call "missing" [])) = none := by
  decide +kernel

theorem source_guards_are_not_erased :
    ExtractionLoops.expand program.env (.guard [] qecSource.body) = none := by decide +kernel

def omittedIteration := ExtractionLoops.normalized qecSource (qecInstructions.take 6)

theorem missing_iteration_refused :
    ExtractionSequence.check omittedIteration qecCode timing program.env extractionRegions raw =
      false := by decide +kernel

def extendedSource := { qecSource with body :=
  match qecSource.body with
  | .forRange name lo _ body => .forRange name lo (.lit 5) body
  | body => body }

def extendedInstructions :=
  (ExtractionLoops.expand program.env extendedSource.body).get (by decide +kernel)

theorem extra_iteration_needs_its_output :
    (ExtractionSequence.infer (ExtractionLoops.normalized extendedSource extendedInstructions)
      program.env raw).isNone = true := by decide +kernel

theorem machines_use_the_same_source : qecSource = NestedWide.qecSource := by decide +kernel

theorem grounded_parent_scope_is_closed : extractionRegions.all (fun part ↦
    part.request.site.eparents.toList.flatten.all (fun f ↦ f.boundDepth == 0)) = true := by
  decide +kernel

#verify_clean shadowing_uses_enclosing_bounds
#verify_clean symbolic_iteration_count
#verify_clean binder_does_not_escape
#verify_clean descending_range_is_empty
#verify_clean scalar_path_refuses_table_bounds
#verify_clean scalar_path_refuses_table_rounds
#verify_clean source_calls_are_not_erased
#verify_clean source_guards_are_not_erased
#verify_clean missing_iteration_refused
#verify_clean extra_iteration_needs_its_output
#verify_clean machines_use_the_same_source
#verify_clean grounded_parent_scope_is_closed
end FormalRV.Examples.ExtractionSequence.LoopControls
