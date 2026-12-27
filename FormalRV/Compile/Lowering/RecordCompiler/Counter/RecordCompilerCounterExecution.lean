import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerPairSchedule
import FormalRV.Compile.Lowering.RecordCompiler.Descending.DescendingCounterReplay

/-!
# Descending source replay of a counter-loop body receipt

This module proves `histories`: an accepted body receipt in the actual counter and source-binder environment
yields the descending source replay and exact record histories. Per-trip replay and output histories are
conclusions; admission and resource inequalities are supplied by the loop checker.
-/

namespace FormalRV.Compile.RecordCompilerCounterExecution

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open RecursiveRecordSummary (Tracks)
open LoopPairContext (environment context)

theorem histories (d : Receipt cfg scope offset above depth [] decls serial
      (entry [] source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (counter binder : String)
    (scalars : LoopSourceContext.Scalars env ctx)
    (hi : FormalRV.QEC.Parametric.IdxExpr)
    (sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (indexed : SourceIndex.lower sourceHi = some hi)
    (hiFree : IndexScope.absent counter hi = true)
    (sourceFree : counter ∉ source.scalarNames)
    (arrays : ctx.aenv = env.arrays)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry [] source imports initial).core = true)
    (counterUnused : ScopedLoopBinderContext.free counter offset above
      (entry [] source imports initial).core = true)
    (counterRecords : RecursiveRecordBinderContext.free counter
      (entry [] source imports initial).records = true)
    (counterBase : IndexScope.absent counter cfg.base = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry [] source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < env.eval hi, PlacedAllocation.Ready
      (environment env counter binder i (env.eval hi - 1 - i)) offset.logical above
        (entry [] source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < env.eval hi, SymbolicSelectorRange.Holds
      (environment env counter binder i (env.eval hi - 1 - i)) scope)
    (names : ∀ i < env.eval hi,
      ChoiceSpine.Fresh (environment env counter binder i (env.eval hi - 1 - i)))
    (fuel : Nat)
    (ordered : ∀ i, i + 1 < env.eval hi → ReservationTraversal.Ordered
      (bases (environment env counter binder i (env.eval hi - 1 - i)) offset
        (position output.after.core))
      (bases (environment env counter binder (i + 1) (env.eval hi - 1 - (i + 1))) offset
        (position (entry [] source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above
      (environment env counter binder 0 (env.eval hi - 1 - 0))
      (context ctx counter binder 0 (env.eval hi - 1 - 0))
      (entry [] source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env counter binder 0 (env.eval hi - 1 - 0)) offset
        (entry [] source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (environment env counter binder 0 (env.eval hi - 1 - 0))
      (entry [] source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ env.eval hi, cursors i ≠ []) ∧
      (∀ i < env.eval hi, ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env counter binder i (env.eval hi - 1 - i))
          (context ctx counter binder i (env.eval hi - 1 - i))
          (entry [] source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg
          (environment env counter binder i (env.eval hi - 1 - i)) offset
          (entry [] source imports initial).core c ∧
        Tracks (environment env counter binder i (env.eval hi - 1 - i))
          (entry [] source imports initial).records c.records) ∧
      (∀ i < env.eval hi,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand [] fuel
            (context ctx counter binder i (env.eval hi - 1 - i)) source)
          (DynamicPreparationMatch.spine
            (d.tree (environment env counter binder i (env.eval hi - 1 - i))))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (environment env counter binder i (env.eval hi - 1 - i))
            (RecursiveRecordExtension.since (entry [] source imports initial).records
              output.after.records) before.records final.records) ∧
      SparseReplay.Derivation cfg.code decls inputs
        (SourceExecution.expand [] fuel ctx (.forRangeDown binder sourceHi source))
        (DynamicPreparationMatch.spine (DescendingCounterSyntax.tree d env counter binder hi))
        (cursors (env.eval hi)) ∧
      (0 < env.eval hi → ∀ c ∈ cursors (env.eval hi),
        Invariant cfg offset above
          (environment env counter binder (env.eval hi - 1) (env.eval hi - 1 - (env.eval hi - 1)))
          (context ctx counter binder (env.eval hi - 1) (env.eval hi - 1 - (env.eval hi - 1)))
          output.after.core c ∧
        ScopedResourceContext.Invariant cfg
          (environment env counter binder (env.eval hi - 1) (env.eval hi - 1 - (env.eval hi - 1)))
          offset
            output.after.core c) := by
  obtain ⟨cursors, origin, nonemptyCursors, invariants, steps, finalValid⟩ :=
    RecordCompilerPairSchedule.complete d env ctx counter binder scalars
      (fun i ↦ env.eval hi - 1 - i) (env.eval hi) unused counterUnused counterRecords counterBase
      recordFree baseFree ready fresh data positive rounds held names fuel ordered inputs nonempty
      valid floors tracked
  refine ⟨cursors, origin, nonemptyCursors, invariants, steps, ?_, finalValid⟩
  rw [← origin]
  apply DescendingCounterReplay.source_descending d env ctx scalars arrays counter binder sourceHi
    hi indexed sourceFree fuel cursors
  intro i inside
  simpa only [DescendingCounterSyntax.iteration_value env counter binder hi hiFree i,
    environment, context, DescendingCounterReplay.context] using! (steps i inside).1

#verify_clean histories

end FormalRV.Compile.RecordCompilerCounterExecution
