import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLoopReentry

/-!
# Cursor paths of retained record-context loop iterations

This module proves that retained iterations of an accepted record-context body construct their own cursor
paths (`histories`): the exact suffix of each body summary is composed along actual predecessor branches,
including recursive ranges and optional histories, without treating reservations as writes. `tree`, `program`
and `decoding` give the retained loop syntax and its decoding, and `source_range` and `range_records` give the
source replay and the returned range records.
-/

namespace FormalRV.Compile.RecordContextLoopExecution

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (Lowered)
open RecordContextLoopReentry (entry)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open LoopBinderContext (environment)
open RecursiveRecordSummary (Tracks)

theorem histories (d : Lowered cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (lower count : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready (environment env binder lower i) offset.logical
      above (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < count, SymbolicSelectorRange.Holds (environment env binder lower i) scope)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i)) (fuel : Nat)
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after.core))
      (bases (environment env binder lower (i + 1)) offset
        (position (entry gadgets source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder lower 0)
      (LoopSourceContext.iteration ctx binder lower 0)
      (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder lower 0) offset (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (environment env binder lower 0)
      (entry gadgets source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder lower i)
          (LoopSourceContext.iteration ctx binder lower i)
          (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower i) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (environment env binder lower i)
          (entry gadgets source imports initial).records c.records) ∧
      ∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder lower i)
            source)
          (DynamicPreparationMatch.spine (d.tree (environment env binder lower i)))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (environment env binder lower i)
            (RecursiveRecordExtension.since (entry gadgets source imports initial).records
              output.after.records) before.records final.records := by
  induction count with
  | zero =>
      refine ⟨fun _ ↦ inputs, rfl, ?_, by intros; omega⟩
      intro i inside
      have equal : i = 0 := by omega
      subst i
      exact ⟨nonempty, fun c member ↦ ⟨valid c member, floors c member, tracked c member⟩⟩
  | succ count ih =>
      obtain ⟨cursors, origin, invariants, steps⟩ :=
        ih (fun i inside ↦ ready i (by omega)) (fun i inside ↦ held i (by omega))
          (fun i inside ↦ names i (by omega)) (fun i inside ↦ ordered i (by omega))
      obtain ⟨after, replay, reentered, exactHistory⟩ := RecordContextLoopReentry.step d env ctx
        binder (lower + count) (lower + (count + 1)) unused recordFree baseFree (cursors count)
        (invariants count le_rfl).1
        (fun c member ↦ ((invariants count le_rfl).2 c member).1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.2)
        (ready count (by omega)) fresh data positive rounds (held count (by omega))
        (names count (by omega)) fuel (ordered count (by omega))
      refine ⟨Function.update cursors (count + 1) after, by simpa using! origin, ?_, ?_⟩
      · intro i inside
        by_cases last : i = count + 1
        · subst i
          simpa using! And.intro (replay.nonempty (invariants count le_rfl).1) reentered
        · have earlier : i ≤ count := by omega
          simpa [Function.update_of_ne last] using! invariants i earlier
      · intro i inside
        by_cases last : i = count
        · subst i
          simpa using! And.intro replay exactHistory
        · have earlier : i < count := by omega
          have unequal : i ≠ count + 1 := by omega
          have successor : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne unequal, Function.update_of_ne successor] using!
            steps i earlier

def tree (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr) :
    GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi - env.eval lo)).map
    (fun i ↦ d.tree (environment env binder (env.eval lo) i)))) .skip

def program (instructions : List FormalRV.QParamQEC.Syntax.Prog) (binder : String)
    (lo hi : FormalRV.QEC.Parametric.IdxExpr) : FormalRV.QParamQEC.Syntax.Prog :=
  .forRange binder lo hi (ScopedControlLowering.pack instructions)

noncomputable def decoding
    (d : Lowered cfg scope offset above depth sourceGadgets decls serial before source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets (d.budget + 2) fuel (CheckedExecution.targetContext env)
      [program output.instructions binder lo hi] (tree d env binder lo hi) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ d.tree (environment env binder (env.eval lo) i))
  · intro i inside
    have receipt := d.decoding (environment env binder (env.eval lo) i) gadgets fuel
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    exact TargetContinuation.budget receipt 1
  · exact .nil

theorem source_range (d : Lowered cfg scope offset above depth gadgets decls serial before source
      output)
    (env : Environment) (ctx : Instrument.Context)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (binder : String) (lo hi : FormalRV.Shor.Program.GateLang.GExpr)
    (targetLo targetHi : FormalRV.QEC.Parametric.IdxExpr)
    (loweredLo : SourceIndex.lower lo = some targetLo)
    (loweredHi : SourceIndex.lower hi = some targetHi) (fuel : Nat)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi - env.eval targetLo,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel
          (LoopSourceContext.iteration ctx binder (env.eval targetLo) i) source)
        (DynamicPreparationMatch.spine (d.tree (environment env binder (env.eval targetLo) i)))
        (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand gadgets fuel ctx (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine (tree d env binder targetLo targetHi))
      (cursors (env.eval targetHi - env.eval targetLo)) := by
  have result := SparsePreparationLoop.range cfg.code decls cursors
    (fun i ↦ SourceExecution.expand gadgets fuel
      (LoopSourceContext.iteration ctx binder (env.eval targetLo) i) source)
    (fun i ↦ DynamicPreparationMatch.spine (d.tree (environment env binder (env.eval targetLo) i)))
    (env.eval targetHi - env.eval targetLo) 0 (fun i _ hi ↦ steps i (by omega))
  simp only [SourceComposition.expansion, SourceExecution.expandBody]
  have lower : ctx.index lo = env.eval targetLo :=
    LoopSourceContext.index scalars arrays loweredLo
  have upper : ctx.index hi = env.eval targetHi :=
    LoopSourceContext.index scalars arrays loweredHi
  rw [lower, upper]
  simpa only [SourceComposition.expansion, tree, DynamicPreparationMatch.spine,
    ParametricExpansion.spine_sequence, List.append_nil, List.range'_eq_map_range, List.map_map,
    Function.comp_def, Nat.zero_add, LoopSourceContext.iteration, LoopSourceContext.bind] using!
      result

theorem range_records (env : Environment) (binder : String)
    (lo hi : FormalRV.QEC.Parametric.IdxExpr) (summary : RecursiveRecordSummary.Summary)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi - env.eval lo, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
      RecursiveRecordHistory.Execution (environment env binder (env.eval lo) i)
        summary before.records final.records) :
    ∀ final ∈ cursors (env.eval hi - env.eval lo), ∃ before ∈ cursors 0,
      RecursiveRecordHistory.Execution env (.range binder lo hi summary)
        before.records final.records := by
  intro final member
  obtain ⟨nodes, initial, last, transitions⟩ := RecursiveRecordHistory.path
    (fun i ↦ environment env binder (env.eval lo) i) (fun _ ↦ summary) cursors
    (env.eval hi - env.eval lo) steps final member
  have executed := RecursiveRecordHistory.Execution.range env binder lo hi summary
    (fun i ↦ (nodes i).records) transitions
  exact ⟨nodes 0, initial, last ▸ executed⟩

#verify_clean histories
#verify_clean decoding
#verify_clean source_range
#verify_clean range_records

end FormalRV.Compile.RecordContextLoopExecution
