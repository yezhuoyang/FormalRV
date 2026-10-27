import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerCertificate

/-!
# Loop reentry and iteration for a compositional receipt

This module gives loop reentry and iteration for a compositional receipt, independent of which recursive
compiler constructed its body: `correct`, `step` and `histories` take the exact histories and effects from
that body receipt. `tree`, `program` and `decoding` give the retained loop syntax and decoding, and
`source_range` its source replay.
-/

namespace FormalRV.Compile.RecordCompilerIteration

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry entry_twice)
open ScopedSparseReplay (Invariant)
open ScopedLoopBodyReentry (effects)
open ScopedResourceWindows (bases position)
open ScopedLoopIterations (environment)
open RecursiveRecordSummary (Tracks)

theorem correct (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    let returned := entry gadgets source before output.after.core
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      PlacedAllocation.Ready env offset.logical above returned.core.position.bindings ∧
      (∀ c ∈ after,
        Invariant cfg offset above env ctx output.after.core c ∧
        ScopedResourceContext.Invariant cfg env offset output.after.core c ∧
        Invariant cfg offset above env ctx returned.core c ∧
        ScopedResourceContext.Invariant cfg env offset returned.core c ∧
        Tracks env returned.records c.records) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records := by
  obtain ⟨after, replay, exiting, resources, histories⟩ := d.correct_histories_context env ctx
    inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
  have branches := SparseSourceEffects.inferred replay
  obtain ⟨newer, shape⟩ := d.ports
  refine ⟨after, replay, ScopedEffectLoopEntry.ready (d.ready env ready fresh) shape fresh,
    ?_, histories⟩
  intro c member
  obtain ⟨input, inputMember, kept⟩ := branches c member
  have returned := ScopedEffectLoopEntry.restore cfg env ctx (effects gadgets source) offset above
    before.core output.after.core output.after.core input c (valid input inputMember)
    (exiting c member) (resources c member) kept (ReservationTraversal.Ordered.refl _)
  exact ⟨exiting c member, resources c member, returned.1, returned.2,
    RecursiveRecordMask.reenter env (effects gadgets source) before.records input c kept
      (tracked input inputMember)⟩

theorem step {initial : ScopedSequenceRecords.State}
    (d : Receipt cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (first second : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (EnvironmentTransport.bind env binder first)
      (LoopSourceContext.bind ctx binder first) (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder first) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (EnvironmentTransport.bind env binder first)
      (entry gadgets source imports initial).records c.records)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder first) offset.logical
      above (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds (EnvironmentTransport.bind env binder first) scope)
    (names : ChoiceSpine.Fresh (EnvironmentTransport.bind env binder first)) (fuel : Nat)
    (ordered : ReservationTraversal.Ordered
      (bases (EnvironmentTransport.bind env binder first) offset (position output.after.core))
      (bases (EnvironmentTransport.bind env binder second) offset
        (position (entry gadgets source imports initial).core))) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (LoopSourceContext.bind ctx binder first) source)
      (DynamicPreparationMatch.spine (d.tree (EnvironmentTransport.bind env binder first))) after ∧
      (∀ c ∈ after,
        Invariant cfg offset above (EnvironmentTransport.bind env binder second)
          (LoopSourceContext.bind ctx binder second) (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder second) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (EnvironmentTransport.bind env binder second)
          (entry gadgets source imports initial).records c.records) ∧
      ∀ final ∈ after, ∃ before ∈ inputs,
        RecursiveRecordHistory.Execution (EnvironmentTransport.bind env binder first)
          (RecursiveRecordExtension.since (entry gadgets source imports initial).records
            output.after.records) before.records final.records := by
  obtain ⟨after, replay, _, reentered, histories⟩ := correct d
    (EnvironmentTransport.bind env binder first) (LoopSourceContext.bind ctx binder first) inputs
    nonempty valid floors tracked ready fresh data positive rounds held names fuel
  simp only [entry_twice] at reentered
  refine ⟨after, replay, ?_, ?_⟩
  · intro c member
    obtain ⟨_, _, current, resources, records⟩ := reentered c member
    have next := ScopedLoopBinderContext.transfer_context env ctx binder first second cfg offset
      above (entry gadgets source imports output.after.core).core
      (entry gadgets source imports initial).core c rfl rfl unused baseFree current resources
      ordered
    exact ⟨next.1, next.2, (RecursiveRecordBinderContext.tracks env binder second _ recordFree).mpr
      ((RecursiveRecordBinderContext.tracks env binder first _ recordFree).mp records)⟩
  · intro final member
    obtain ⟨before, present, extension⟩ := histories final member
    exact ⟨before, present, extension.execution⟩

theorem histories (d : Receipt cfg scope offset above depth gadgets decls serial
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
      obtain ⟨after, replay, reentered, exactHistory⟩ := step d env ctx
        binder (lower + count) (lower + (count + 1)) unused recordFree baseFree (cursors count)
        (invariants count le_rfl).1
        (fun c member ↦ ((invariants count le_rfl).2 c member).1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.2)
        (ready count (by omega)) fresh data positive rounds (held count (by omega))
        (names count (by omega)) fuel (ordered count (by omega))
      refine ⟨Function.update cursors (count + 1) after, by simpa using origin, ?_, ?_⟩
      · intro i inside
        by_cases last : i = count + 1
        · subst i
          simpa using And.intro (replay.nonempty (invariants count le_rfl).1) reentered
        · have earlier : i ≤ count := by omega
          simpa [Function.update_of_ne last] using invariants i earlier
      · intro i inside
        by_cases last : i = count
        · subst i
          simpa using And.intro replay exactHistory
        · have earlier : i < count := by omega
          have unequal : i ≠ count + 1 := by omega
          have successor : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne unequal, Function.update_of_ne successor] using
            steps i earlier

def tree (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr) :
    GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi - env.eval lo)).map
    (fun i ↦ d.tree (environment env binder (env.eval lo) i)))) .skip

def program (instructions : List FormalRV.QParamQEC.Syntax.Prog) (binder : String)
    (lo hi : FormalRV.QEC.Parametric.IdxExpr) : FormalRV.QParamQEC.Syntax.Prog :=
  .forRange binder lo hi (ScopedControlLowering.pack instructions)

noncomputable def decoding
    (d : Receipt cfg scope offset above depth sourceGadgets decls serial before source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets (d.budget + 2) fuel (RelocatedSurgerySyntax.context env)
      [program output.instructions binder lo hi] (tree d env binder lo hi) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ d.tree (environment env binder (env.eval lo) i))
  · intro i inside
    have receipt := d.decoding (environment env binder (env.eval lo) i) gadgets fuel
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    exact TargetContinuation.budget receipt 1
  · exact .nil

theorem source_range (d : Receipt cfg scope offset above depth gadgets decls serial before source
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
    Function.comp_def, Nat.zero_add, LoopSourceContext.iteration, LoopSourceContext.bind] using
      result

#verify_clean correct
#verify_clean step
#verify_clean histories
#verify_clean decoding
#verify_clean source_range

end FormalRV.Compile.RecordCompilerIteration
