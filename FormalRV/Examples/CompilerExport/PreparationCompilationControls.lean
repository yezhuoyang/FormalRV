import FormalRV.Examples.CompilerExport.AllFixtures
import FormalRV.Compile.Execution.PreparationMatch

/-!
Dynamic preparation regression gates on unchanged OCaml exports and direct port mutations.
These tests exercise exact species, band extent, all three CCZ ports, and newest-writer
addressing. Matrix preparation laws are proved independently in PreparationStates.
-/

namespace FormalRV.CompilerExportTests.PreparationCompilationControls

open FormalRV.QParamQEC.Syntax (SourceFile File)
open FormalRV.QParamPPM
open FormalRV.Compile
open TranslationValidation (Environment)

def checkFixture (source : SourceFile) (target : File) (environment : Environment := {}) : Bool :=
  ValidationTraversal.checkFile source target environment 1000 &&
    match target.codes, source.progBody with
    | [code], some program =>
        match TargetExecution.expand target.gadgets 128 8 ⟨environment, {}, "LogicalAncilla"⟩
            target.body.spine with
        | .error _ => false
        | .ok actions => PreparationMatch.check code target.mergedDecls {}
            (SourceExecution.expand source.gadgets 8
              { env := environment.vars, aenv := environment.arrays } program) actions
    | _, _ => false

theorem t_delivery_actual_export : checkFixture MagicPort.source MagicPort.target = true := by decide

theorem y_delivery_actual_export : checkFixture EncodedY.source EncodedY.target = true := by decide

theorem ccz_delivery_actual_export : checkFixture CCZPort.source CCZPort.target = true := by decide

theorem wrong_delivery_and_missing_y_refused :
    checkFixture WrongMagicDestination.source WrongMagicDestination.target = false ∧
      checkFixture MissingEncodedY.source MissingEncodedY.target = false := by decide

private def prep (species : MagicSpecies) (destination : Nat) : SourceExecution.Action :=
  .leaf {} (.prepMagic species (.lit destination))

private def ancFrame (indices : List Nat) : SourceExecution.Action :=
  .leaf {} (.frameP (indices.map fun i ↦ ⟨.lit i, .x, .anc⟩))

private def targetFrame (indices : List Nat) : TargetExecution.Action :=
  .frame (indices.map fun i ↦ ("LogicalAncilla", i, 0, .x))

private def repeatedSource : SourceExecution.Action :=
  .seq (prep .tState 7) (.seq (prep .yState 7) (ancFrame [7]))

private def repeatedTarget : List TargetExecution.Action :=
  [.preparation .tState "LogicalAncilla" (0, 1),
   .preparation .yState "LogicalAncilla" (1, 2), targetFrame [1]]

theorem repeat_preparation_uses_newest_port :
    PreparationMatch.check CodeInterpretation.lp2 [] {} repeatedSource repeatedTarget = true := by decide

theorem stale_preparation_port_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {} repeatedSource
      [repeatedTarget[0]'(by decide), repeatedTarget[1]'(by decide), targetFrame [0]] = false := by decide

theorem reused_logical_allocation_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {} repeatedSource
      [.preparation .tState "LogicalAncilla" (0, 1),
       .preparation .yState "LogicalAncilla" (0, 1), targetFrame [0]] = false := by decide

theorem ccz_uses_three_blocks_even_for_k_two :
    PreparationMatch.check CodeInterpretation.lp2 [] {}
      (.seq (prep .cczState 7) (ancFrame [7, 8, 9]))
      [.preparation .cczState "LogicalAncilla" (0, 3), targetFrame [0, 1, 2]] = true := by decide

theorem packed_ccz_wrong_extent_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {}
      (.seq (prep .cczState 7) (ancFrame [7, 8, 9]))
      [.preparation .cczState "LogicalAncilla" (0, 2), targetFrame [0, 1, 2]] = false := by decide

theorem wrong_resource_species_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {} (prep .tState 7)
      [.preparation .yState "LogicalAncilla" (0, 1)] = false := by decide

theorem wrong_resource_family_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {} (prep .tState 7)
      [.preparation .tState "LogicData" (0, 1)] = false := by decide

theorem extra_delivery_suffix_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {} (prep .tState 7)
      [.preparation .tState "LogicalAncilla" (0, 1),
       .preparation .tState "LogicalAncilla" (1, 2)] = false := by decide

theorem no_logical_slot_refused :
    PreparationMatch.check { CodeInterpretation.lp2 with k := 0 } [] {} (prep .tState 7)
      [.preparation .tState "LogicalAncilla" (0, 1)] = false := by decide

theorem unused_ancilla_port_refused :
    PreparationMatch.check CodeInterpretation.lp2 [] {}
      (.seq (prep .tState 7) (ancFrame [8]))
      [.preparation .tState "LogicalAncilla" (0, 1), targetFrame [0]] = false := by decide

#verify_clean t_delivery_actual_export
#verify_clean y_delivery_actual_export
#verify_clean ccz_delivery_actual_export
#verify_clean wrong_delivery_and_missing_y_refused
#verify_clean repeat_preparation_uses_newest_port
#verify_clean stale_preparation_port_refused
#verify_clean reused_logical_allocation_refused
#verify_clean ccz_uses_three_blocks_even_for_k_two
#verify_clean packed_ccz_wrong_extent_refused
#verify_clean wrong_resource_species_refused
#verify_clean wrong_resource_family_refused
#verify_clean extra_delivery_suffix_refused
#verify_clean no_logical_slot_refused
#verify_clean unused_ancilla_port_refused

end FormalRV.CompilerExportTests.PreparationCompilationControls
