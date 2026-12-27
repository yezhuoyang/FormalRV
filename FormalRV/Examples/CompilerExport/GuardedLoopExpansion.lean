import FormalRV.Examples.CompilerExport.GuardedLoopReplay

/-! Complete source and target expansion of the actual emitted guarded loop, at arbitrary
trip count. The replay carries all branch cursors through the loop's ordered iteration. -/
namespace FormalRV.CompilerExportTests.GuardComposition.Loop

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def tree (count : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map (bodyTree count))) .skip

def expanded (count : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment count)) (source.progBody.getD .nop)

theorem source_expanded (count : Nat) : expanded count =
    SourceExecution.sequence ((List.range count).map
      (fun i ↦ GuardedCycle.body (context count i) site)) := by
  simp [expanded, source, SourceExecution.expand, SourceExecution.expandBody,
    GuardedCycle.body, context, inside, environment, CheckedExecution.sourceContext,
    Instrument.Context.index, nexpr_eval, site]

def plan (count : Nat) : DynamicReplay.Plan code target.mergedDecls
    [DynamicFileStructure.initialCursor (environment count)] (expanded count)
    (DynamicPreparationMatch.spine (tree count)) (cursors count count) := by
  have h := ParametricReplay.range code target.mergedDecls (cursors count)
    (fun i ↦ GuardedCycle.body (context count i) site)
    (fun i ↦ DynamicPreparationMatch.spine (bodyTree count i)) count 0
    (fun i _ _ ↦ step count i)
  simpa only [source_expanded, tree, DynamicPreparationMatch.spine,
    ParametricExpansion.spine_sequence, List.map_map, List.append_nil,
    List.range'_eq_map_range, Nat.zero_add, cursors] using! h

theorem target_expanded (count : Nat) :
    GuardedTargetExecution.expand target.gadgets 128 8
      (CheckedExecution.targetContext (environment count)) target.body.spine =
        .ok (tree count) := by
  apply ParametricExpansion.target_range _ 126 8 _ _ _ _ _ (bodyTree count)
  intro i hi
  simp [GuardedTargetExecution.expand, GuardedTargetExecution.atomic, TargetExecution.expand,
    readPrefix, CheckedExecution.targetContext, environment, inside,
    Environment.eval, nexpr_eval, ValidationTraversal.offsetBand, Band.at,
    TargetExecution.Context.selector, ValidationTraversal.CallFrame.classical,
    bodyTree, GuardedCycle.targetBody, ExecutionMatch.finalPair, protocol, raw, targetBody,
    target, Prog.spine, Protocol.instructions, ValidationTraversal.CallFrame.protocol,
    Except.bind, pure, Pure.pure, Except.pure]
  rfl

#verify_clean source_expanded
#verify_clean plan
#verify_clean target_expanded

end FormalRV.CompilerExportTests.GuardComposition.Loop
