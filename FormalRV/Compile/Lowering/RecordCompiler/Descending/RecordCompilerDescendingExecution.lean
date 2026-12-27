import FormalRV.Compile.Lowering.RecordCompiler.Descending.RecordCompilerDescending

/-!
# Descending source replay from a positioned body receipt

This module derives exact source replay in descending order from a positioned recursive body receipt (`tree`,
`source_descending`, `histories`). The last body is executed without fictitious reentry at the clamped zero
binder, with `ExitBounds` and `last_bounds` bounding the exit position, and `certifies` gives the sparse-replay
certificate of the whole descending loop.
-/

namespace FormalRV.Compile.RecordCompilerDescendingExecution

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open RecordCompilerDescending (Result)
open EnvironmentTransport (bind)

def tree (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (binder : String) (hi : IdxExpr) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi)).map
    (fun i ↦ d.tree (bind env binder (env.eval hi - 1 - i))))) .skip

theorem source_descending
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (binder : String) (hi : FormalRV.Shor.Program.GateLang.GExpr)
    (targetHi : FormalRV.QEC.Parametric.IdxExpr)
    (loweredHi : SourceIndex.lower hi = some targetHi) (fuel : Nat)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel
          (LoopSourceContext.bind ctx binder (env.eval targetHi - 1 - i)) source)
        (DynamicPreparationMatch.spine
          (d.tree (EnvironmentTransport.bind env binder (env.eval targetHi - 1 - i))))
        (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand gadgets fuel ctx (.forRangeDown binder hi source))
      (DynamicPreparationMatch.spine (tree d env binder targetHi))
      (cursors (env.eval targetHi)) := by
  have result := SparsePreparationLoop.range cfg.code decls cursors
    (fun i ↦ SourceExecution.expand gadgets fuel
      (LoopSourceContext.bind ctx binder (env.eval targetHi - 1 - i)) source)
    (fun i ↦ DynamicPreparationMatch.spine
      (d.tree (EnvironmentTransport.bind env binder (env.eval targetHi - 1 - i))))
    (env.eval targetHi) 0 (fun i _ hi ↦ steps i (by omega))
  simp only [SourceComposition.expansion, SourceExecution.expandBody]
  have upper : ctx.index hi = env.eval targetHi :=
    LoopSourceContext.index scalars arrays loweredHi
  rw [upper]
  have reverse : (List.range (env.eval targetHi)).reverse =
      (List.range (env.eval targetHi)).map (fun i ↦ env.eval targetHi - 1 - i) := by
    conv_lhs => rw [List.range_eq_range', List.reverse_range']
    simp
  rw [reverse, List.map_map]
  simpa only [SourceComposition.expansion, tree, DynamicPreparationMatch.spine,
    ParametricExpansion.spine_sequence, List.append_nil, List.range'_eq_map_range, List.map_map,
    Function.comp_def, Nat.zero_add, LoopSourceContext.iteration, LoopSourceContext.bind] using!
      result

theorem histories
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment) (ctx : Instrument.Context) (sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (indexed : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k)
    (rounds : 0 < cfg.code.d) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel : Nat) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ env.eval hi, cursors i ≠ []) ∧
      SparseReplay.Derivation cfg.code decls inputs
        (SourceExecution.expand gadgets fuel ctx (.forRangeDown binder sourceHi source))
        (DynamicPreparationMatch.spine (tree result.lowered env binder hi))
        (cursors (env.eval hi)) ∧
      (∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
        RecursiveRecordHistory.Execution (bind env binder (env.eval hi - 1 - i))
          (RecursiveRecordExtension.since result.entry.records result.body.after.records)
          before.records final.records) ∧
      (∀ i < env.eval hi, ScopedPortHistory.Branches
        (bind env binder (env.eval hi - 1 - i)) offset.logical above
        result.entry.core.position.bindings.ports result.body.after.core.position.bindings.ports
        (cursors i) (cursors (i + 1))) ∧
      (0 < env.eval hi → ∀ c ∈ cursors (env.eval hi),
        ScopedSparseReplay.Invariant cfg offset above (bind env binder 0)
          (LoopSourceContext.bind ctx binder 0) result.body.after.core c ∧
        ScopedResourceContext.Invariant cfg (bind env binder 0) offset
          result.body.after.core c) := by
  have entered := fun c member ↦ result.initial_context env ctx c (valid c member)
    (floors c member) (tracked c member)
  obtain ⟨cursors, origin, inhabited, invariants, steps, finalValid⟩ :=
    RecordCompilerSchedule.complete result.lowered env ctx binder
      (fun i ↦ env.eval hi - 1 - i) (env.eval hi) result.unused result.recordFree result.baseFree
      (fun i inside ↦ result.iteration_ready env ready i inside) result.fresh data positive rounds
      (fun i inside ↦ (result.lexical env held names i inside).1)
      (fun i inside ↦ (result.lexical env held names i inside).2) fuel
      (fun i inside ↦ result.budget.ordered env i inside) inputs nonempty
      (fun c member ↦ (entered c member).1) (fun c member ↦ (entered c member).2.1)
      (fun c member ↦ (entered c member).2.2)
  obtain ⟨input, present⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have replay := source_descending result.lowered env ctx (valid input present).exact.scope.scalars
    (valid input present).exact.scope.arrays binder sourceHi hi indexed fuel cursors
    (fun i inside ↦ (steps i inside).1)
  rw [origin] at replay
  refine ⟨cursors, origin, inhabited, replay, fun i inside ↦ (steps i inside).2, ?_, ?_⟩
  · intro i inside
    exact result.lowered.portHistory (bind env binder (env.eval hi - 1 - i))
      (LoopSourceContext.bind ctx binder (env.eval hi - 1 - i)) (cursors i)
      (inhabited i (by omega)) (fun c member ↦ (invariants i inside c member).1)
      (fun c member ↦ (invariants i inside c member).2.1)
      (fun c member ↦ (invariants i inside c member).2.2)
      (result.iteration_ready env ready i inside) result.fresh data positive rounds
      (result.lexical env held names i inside).1 (result.lexical env held names i inside).2 fuel
      (steps i inside).1
  · simpa only [Nat.sub_self] using! finalValid

structure ExitBounds (env : Environment) (endPosition : ReservationTraversal.Bases)
    (cursor : Cursor) : Prop where
  allocation : cursor.reserved ≤ endPosition.logical
  records : ∀ pair ∈ cursor.records.used, pair.2 ≤ endPosition.record
  physical : ∀ pair ∈ env.usedAncilla, pair.2 ≤ endPosition.physical
  classical : ∀ pair ∈ env.usedRecord, pair.2 ≤ endPosition.record
  syndrome : ∀ pair ∈ env.usedSyndrome, pair.2 ≤ endPosition.syndrome

theorem last_bounds
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment) (ctx : Instrument.Context) (cursor : Cursor) (nonempty : 0 < env.eval hi)
    (valid : ScopedSparseReplay.Invariant cfg offset above (bind env binder 0)
      (LoopSourceContext.bind ctx binder 0) result.body.after.core cursor)
    (floors : ScopedResourceContext.Invariant cfg (bind env binder 0) offset
      result.body.after.core cursor) :
    ExitBounds env (ScopedResourceWindows.bases env offset result.budget.exit) cursor := by
  have ordered := result.budget.finish env (env.eval hi - 1) (by omega)
  simp only [Nat.sub_self] at ordered
  exact ⟨valid.bound.trans ordered.2.2.2,
    fun pair member ↦ (floors.recordCeiling pair member).trans ordered.2.1,
    fun pair member ↦ (floors.physicalFloor pair member).trans ordered.1,
    fun pair member ↦ (floors.recordFloor pair member).trans ordered.2.1,
    fun pair member ↦ (floors.syndromeFloor pair member).trans ordered.2.2.1⟩

theorem certifies
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment) (ctx : Instrument.Context) (sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (indexed : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k)
    (rounds : 0 < cfg.code.d) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs
        (SourceExecution.expand gadgets fuel ctx (.forRangeDown binder sourceHi source))
        (tree result.lowered env binder hi) = some certificate ∧
      (∀ c ∈ certificate.after,
        ExitBounds env (ScopedResourceWindows.bases env offset result.budget.exit) c) ∧
      ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
        cursors (env.eval hi) = certificate.after ∧
        (∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (bind env binder (env.eval hi - 1 - i))
            (RecursiveRecordExtension.since result.entry.records result.body.after.records)
            before.records final.records) ∧
        (∀ i < env.eval hi, ScopedPortHistory.Branches
          (bind env binder (env.eval hi - 1 - i)) offset.logical above
          result.entry.core.position.bindings.ports result.body.after.core.position.bindings.ports
          (cursors i) (cursors (i + 1))) := by
  obtain ⟨cursors, origin, _, replay, records, ports, finalValid⟩ := histories result env ctx
    sourceHi indexed ready data positive rounds held names inputs nonempty valid floors tracked fuel
  obtain ⟨certificate, checked, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, checked, ?_, cursors, origin, ending.symm, records, ports⟩
  intro c member
  rw [ending] at member
  by_cases zero : env.eval hi = 0
  · rw [zero, origin] at member
    rw [result.budget.empty env zero]
    exact ⟨(valid c member).bound, (floors c member).recordCeiling,
      (floors c member).physicalFloor, (floors c member).recordFloor,
      (floors c member).syndromeFloor⟩
  · exact last_bounds result env ctx c (by omega)
      (finalValid (by omega) c member).1 (finalValid (by omega) c member).2

#verify_clean source_descending
#verify_clean histories
#verify_clean last_bounds
#verify_clean certifies

end FormalRV.Compile.RecordCompilerDescendingExecution
