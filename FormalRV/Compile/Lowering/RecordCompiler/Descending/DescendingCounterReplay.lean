import FormalRV.Compile.Lowering.RecordCompiler.Descending.DescendingCounterSyntax
import FormalRV.Compile.Lowering.RecordCompiler.SourceCounterReplay

/-!
# Descending source order versus decoded counter-loop syntax

This module connects the source descending order to the decoded counter-loop syntax without deleting target
bindings (`context`, `source_context`, `source_descending`). The body replay runs in the actual two-binder
environment, and the source transport removes only the unused administrative counter. Cursor histories remain
explicit.
-/

namespace FormalRV.Compile.DescendingCounterReplay

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open DescendingCounterSyntax (iteration tree)

def context (ctx : Instrument.Context) (env : Environment) (counter binder : String)
    (hi : IdxExpr) (i : Nat) : Instrument.Context :=
  LoopSourceContext.bind (LoopSourceContext.bind ctx counter i) binder (env.eval hi - 1 - i)

theorem source_context (ctx : Instrument.Context) (env : Environment) (counter binder : String)
    (hi : IdxExpr) (i fuel : Nat) (source : QParamPPMAST) (free : counter ∉ source.scalarNames) :
    SourceCounterExpansion.Relates
      (SourceExecution.expand [] fuel (context ctx env counter binder hi i) source)
      (SourceExecution.expand [] fuel
        (LoopSourceContext.bind ctx binder (env.eval hi - 1 - i)) source) :=
  (SourceCounterExpansion.emptyGadgets fuel _ _
    ((SourceCounterContext.hidden ctx counter i).binder binder (env.eval hi - 1 - i))
    source free).symm

theorem source_descending
    (d : Receipt cfg scope offset above depth [] decls serial before source output)
    (env : Environment) (ctx : Instrument.Context)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (counter binder : String) (hi : FormalRV.Shor.Program.GateLang.GExpr) (targetHi : IdxExpr)
    (indexed : SourceIndex.lower hi = some targetHi) (free : counter ∉ source.scalarNames)
    (fuel : Nat) (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand [] fuel (context ctx env counter binder targetHi i) source)
        (DynamicPreparationMatch.spine (d.tree (iteration env counter binder targetHi i)))
        (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand [] fuel ctx (.forRangeDown binder hi source))
      (DynamicPreparationMatch.spine (tree d env counter binder targetHi))
      (cursors (env.eval targetHi)) := by
  have result := SparsePreparationLoop.range cfg.code decls cursors
    (fun i ↦ SourceExecution.expand [] fuel
      (LoopSourceContext.bind ctx binder (env.eval targetHi - 1 - i)) source)
    (fun i ↦ DynamicPreparationMatch.spine (d.tree (iteration env counter binder targetHi i)))
    (env.eval targetHi) 0 (fun i _ inside ↦ SourceCounterReplay.replay
      (source_context ctx env counter binder targetHi i fuel source free) (steps i (by omega)))
  simp only [SourceComposition.expansion, SourceExecution.expandBody]
  rw [LoopSourceContext.index scalars arrays indexed]
  have reverse : (List.range (env.eval targetHi)).reverse =
      (List.range (env.eval targetHi)).map (fun i ↦ env.eval targetHi - 1 - i) := by
    conv_lhs => rw [List.range_eq_range', List.reverse_range']
    simp
  rw [reverse, List.map_map, DescendingCounterSyntax.spine_tree]
  simpa only [SourceComposition.expansion, ParametricExpansion.spine_sequence,
    List.append_nil, List.range'_eq_map_range, List.map_map, List.flatMap_map,
    Function.comp_def, Nat.zero_add, LoopSourceContext.bind] using! result

#verify_clean source_context
#verify_clean source_descending

end FormalRV.Compile.DescendingCounterReplay
