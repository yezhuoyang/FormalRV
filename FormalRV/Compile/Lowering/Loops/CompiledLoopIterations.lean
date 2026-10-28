import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext
import FormalRV.Compile.Lowering.Loops.LoopBodyReentry
import FormalRV.Compile.Lowering.Loops.SparsePreparationLoop

/-!
# Branch cursor sequence of a repeatedly compiled loop body

This module constructs the actual branch cursor sequence for a parametric loop body compiled once with
symbolic slot positions: `environment` and `context` bind the iteration, and `entry` gives each iteration's
entry state. Binder hygiene and arithmetic room checks yield each next entry (`step`), and `histories` builds
the histories of all iterations; no intermediate cursors, replay or histories are theorem inputs.
-/

namespace FormalRV.Compile.CompiledLoopIterations

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config State bases)
open HierarchicalLowering (SparseInvariant)

def environment (env : Environment) (binder : String) (lower iteration : Nat) : Environment :=
  EnvironmentTransport.bind env binder (lower + iteration)

def context (env : Environment) (binder : String) (lower iteration : Nat) :=
  CheckedExecution.sourceContext (environment env binder lower iteration)

def entry (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports position : State) :=
  LoopReentryContext.entry (LoopBodyReentry.effects gadgets source) imports position

/-- One accepted body supplies its exit histories and the following iteration's full invariant. -/
theorem step (cfg : Config) (env : Environment) (binder : String) (lower i : Nat)
    (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports position : State)
    (serial fuel : Nat) (decls : List (String × String × Nat)) (result : RecursiveChoice.Result)
    (accepted : RecursiveChoice.lower cfg (entry gadgets source imports position) serial source =
      .ok result)
    (unused : LoopBinderContext.free binder (entry gadgets source imports position).bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg (environment env binder lower i) decls)
    (fresh : ChoiceSpine.Fresh (environment env binder lower i))
    (room : ReservationTraversal.Ordered (bases (environment env binder lower i) result.after)
      (bases (environment env binder lower (i + 1)) (entry gadgets source imports position)))
    (before : List Cursor) (nonempty : before ≠ [])
    (valid : ∀ c ∈ before, SparseInvariant cfg (environment env binder lower i)
      (context env binder lower i) (entry gadgets source imports position) c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (context env binder lower i) source)
      (DynamicPreparationMatch.spine (result.output.tree cfg (environment env binder lower i)))
      after ∧
      (∀ c ∈ after, SparseInvariant cfg (environment env binder lower (i + 1))
        (context env binder lower (i + 1)) (entry gadgets source imports position) c) ∧
      ContextHistory.Branches (environment env binder lower i)
        (entry gadgets source imports position) result.after before after := by
  let start := entry gadgets source imports position
  let effects := LoopBodyReentry.effects gadgets source
  let restored := LoopReentryContext.entry effects start result.after
  obtain ⟨after, replay, exiting, histories⟩ := RecursiveChoice.correct cfg start serial source
    result accepted (environment env binder lower i) (context env binder lower i) decls gadgets
    fuel before positive rounds conditions fresh nonempty valid
  have reentered := LoopReentryContext.branches cfg (environment env binder lower i)
    (context env binder lower i) effects start result.after result.after before after valid exiting
    (SparseSourceEffects.inferred replay) (ReservationTraversal.Ordered.refl _)
  have stable : LoopReentryContext.entry effects start start = start :=
    LoopReentryContext.entry_idempotent effects imports position start
  have samePorts : start.bindings.ports = restored.bindings.ports :=
    by have same := congrArg (fun s : State ↦ s.bindings.ports) stable.symm
       exact same
  have sameRecords : start.bindings.records = restored.bindings.records :=
    by have same := congrArg (fun s : State ↦ s.bindings.records) stable.symm
       exact same
  refine ⟨after, replay, ?_, histories⟩
  intro cursor member
  apply LoopBinderContext.transfer cfg env binder (lower + i) (lower + (i + 1))
    restored start cursor samePorts sameRecords
  · simpa only [LoopBinderContext.free, ← samePorts, ← sameRecords] using unused
  · exact baseFree
  · exact reentered cursor member
  · exact room

/-- Cursor histories are constructed uniformly for every finite trip count. -/
theorem histories (cfg : Config) (env : Environment) (binder : String) (lower count : Nat)
    (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports position : State)
    (serial fuel : Nat) (decls : List (String × String × Nat)) (result : RecursiveChoice.Result)
    (accepted : RecursiveChoice.lower cfg (entry gadgets source imports position) serial source =
      .ok result)
    (unused : LoopBinderContext.free binder (entry gadgets source imports position).bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < count,
      result.output.Conditions cfg (environment env binder lower i) decls)
    (fresh : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i))
    (room : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) result.after)
      (bases (environment env binder lower (i + 1)) (entry gadgets source imports position)))
    (before : List Cursor) (nonempty : before ≠ [])
    (valid : ∀ c ∈ before, SparseInvariant cfg (environment env binder lower 0)
      (context env binder lower 0) (entry gadgets source imports position) c) :
    ∃ cursors : Nat → List Cursor, cursors 0 = before ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        SparseInvariant cfg (environment env binder lower i) (context env binder lower i)
          (entry gadgets source imports position) c) ∧
      ∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel (context env binder lower i) source)
          (DynamicPreparationMatch.spine
            (result.output.tree cfg (environment env binder lower i))) (cursors (i + 1)) ∧
        ContextHistory.Branches (environment env binder lower i)
          (entry gadgets source imports position) result.after (cursors i) (cursors (i + 1)) := by
  induction count with
  | zero =>
      refine ⟨fun _ ↦ before, rfl, ?_, ?_⟩
      · intro i hi
        have equal : i = 0 := by omega
        subst i
        exact ⟨nonempty, valid⟩
      · intro i hi; omega
  | succ count ih =>
      obtain ⟨cursors, initial, invariants, steps⟩ :=
        ih (fun i hi ↦ conditions i (by omega)) (fun i hi ↦ fresh i (by omega))
          (fun i hi ↦ room i (by omega))
      obtain ⟨after, replay, reentered, history⟩ := step cfg env binder lower count gadgets source
        imports position serial fuel decls result accepted unused baseFree positive rounds
        (conditions count (by omega)) (fresh count (by omega)) (room count (by omega))
        (cursors count) (invariants count le_rfl).1 (invariants count le_rfl).2
      refine ⟨Function.update cursors (count + 1) after, ?_, ?_, ?_⟩
      · simpa using initial
      · intro i hi
        by_cases last : i = count + 1
        · subst i
          simpa using And.intro (replay.nonempty (invariants count le_rfl).1) reentered
        · have below : i ≤ count := by omega
          simpa [Function.update_of_ne last] using invariants i below
      · intro i hi
        by_cases last : i = count
        · subst i
          simpa using And.intro replay history
        · have below : i < count := by omega
          have hn : i ≠ count + 1 := by omega
          have hs : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne hn, Function.update_of_ne hs] using steps i below

#verify_clean step
#verify_clean histories

end FormalRV.Compile.CompiledLoopIterations
