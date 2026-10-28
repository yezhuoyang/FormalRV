import FormalRV.Compile.Lowering.Loops.CompiledLoopContext

/-!
# Retained-loop rule for a statically single iteration

This module gives a checked retained-loop rule for a statically single iteration: `lower` produces a `Result`
when the binder is `hygienic`, and the body uses the original imports, as in production R1. `Result.count`,
`enter`, `Result.exit` and `Result.correct` show that accepted lowering constructs the replay and both
returned histories, with `Result.program`, `Result.close` and `Result.decoding` giving the emitted program,
the closed state and its decoding; no re-entry or next-iteration room assumption is needed.
-/

namespace FormalRV.Compile.SingleTripLoop

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State bases)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)

def hygienic (cfg : Config) (state : State) (binder : String) : Bool :=
  LoopBinderContext.free binder state.bindings && IndexScope.absent binder cfg.base &&
    IndexScope.absent binder state.physical && IndexScope.absent binder state.record &&
    IndexScope.absent binder state.syndrome && IndexScope.absent binder state.bindings.next

structure Result (cfg : Config) (state : State) (serial : Nat) (binder : String)
    (lo hi : GExpr) (source : QParamPPMAST) where
  lower : IdxExpr
  upper : IdxExpr
  lower_ok : SourceIndex.lower lo = some lower
  upper_ok : SourceIndex.lower hi = some upper
  once : ArtifactSurface.foldIndex (.sub upper lower) = .lit 1
  hygiene : hygienic cfg state binder = true
  body : RecursiveChoice.Result
  accepted : RecursiveChoice.lower cfg state serial source = .ok body

def lower (cfg : Config) (state : State) (serial : Nat) (binder : String)
    (lo hi : GExpr) (source : QParamPPMAST) :
    Option (Result cfg state serial binder lo hi source) :=
  match hl : SourceIndex.lower lo, hh : SourceIndex.lower hi with
  | some low, some high =>
      if once : ArtifactSurface.foldIndex (.sub high low) = .lit 1 then
        if hygiene : hygienic cfg state binder = true then
          match accepted : RecursiveChoice.lower cfg state serial source with
          | .ok body => some ⟨low, high, hl, hh, once, hygiene, body, accepted⟩
          | .error _ => none
        else none
      else none
  | _, _ => none

def Result.program (result : Result cfg state serial binder lo hi source) : Prog :=
  .forRange binder result.lower result.upper (result.body.output.program cfg)

def Result.close (result : Result cfg state serial binder lo hi source)
    (records : List RecordFamilies.Export) : FamilySparseContext.State :=
  let sub := CallSubstitution.index [(binder, result.lower)]
  { bindings :=
      { ports := LoopPortReturn.summary result.lower result.upper state result.body.after
          state.bindings.ports
        records := .loop (CompiledLoopRecords.family binder result.lower result.upper
          state result.body.after) :: records
        next := sub result.body.after.bindings.next }
    physical := sub result.body.after.physical
    syndrome := sub result.body.after.syndrome
    record := sub result.body.after.record
    serial := result.body.after.serial }

theorem Result.count (result : Result cfg state serial binder lo hi source) (env : Environment) :
    env.eval result.upper - env.eval result.lower = 1 :=
  LoopPortReturn.literal env (.sub result.upper result.lower) 1 result.once

theorem enter (cfg : Config) (state : State) (binder : String) (value : Nat)
    (env : Environment) (cursor : Cursor) (hygiene : hygienic cfg state binder = true)
    (valid : SparseInvariant cfg env (CheckedExecution.sourceContext env) state cursor) :
    SparseInvariant cfg (EnvironmentTransport.bind env binder value)
      (CheckedExecution.sourceContext (EnvironmentTransport.bind env binder value))
      state cursor := by
  obtain ⟨⟨⟨⟨⟨unused, baseFree⟩, physical⟩, record⟩, syndrome⟩, logical⟩ :=
    (by simpa only [hygienic, Bool.and_eq_true_iff] using hygiene)
  obtain ⟨portsFree, recordsFree⟩ := Bool.and_eq_true_iff.mp unused
  let previous := (env.vars.lookup binder).getD 0
  have equivalent := EnvironmentTransport.bind_equivalent env binder previous rfl
  refine ⟨?_, ?_⟩
  · simpa only [LoopBinderContext.eval_free env binder value _ logical] using valid.bound
  refine ⟨⟨⟨?_, rfl, ?_, ?_⟩, ?_, rfl⟩, valid.exact.family, valid.exact.dataFamily,
    ?_, ?_, ?_, ?_, valid.exact.names⟩
  · funext name; exact SourceScope.scalar_lookup _ _
  · simpa only [LoopBinderContext.eval_free env binder value _ baseFree] using
      valid.exact.bindings.scope.placement
  · exact LoopBinderContext.ports env binder previous value _ _ _ portsFree
      (equivalent.ports.mpr valid.exact.bindings.scope.ports)
  · exact LoopBinderContext.records env binder previous value _ _ recordsFree
      (equivalent.records.mpr valid.exact.bindings.records)
  · simpa only [LoopBinderContext.eval_free env binder value _ record] using
      valid.exact.recordCeiling
  · simpa only [LoopBinderContext.eval_free env binder value _ physical] using
      valid.exact.physicalFloor
  · simpa only [LoopBinderContext.eval_free env binder value _ syndrome] using
      valid.exact.syndromeFloor
  · simpa only [LoopBinderContext.eval_free env binder value _ record] using valid.exact.recordFloor

theorem Result.exit (result : Result cfg state serial binder lo hi source)
    (env : Environment) (cursor : Cursor) (records : List RecordFamilies.Export)
    (valid : SparseInvariant cfg (EnvironmentTransport.bind env binder (env.eval result.lower))
      (CheckedExecution.sourceContext
        (EnvironmentTransport.bind env binder (env.eval result.lower))) result.body.after cursor)
    (ports : SymbolicPorts.Tracks env cursor.family (result.close records).bindings.ports
      cursor.addressing.ancilla)
    (tracked : RecordFamilies.Tracks env (result.close records).bindings.records cursor.records) :
    FamilySparseContext.Invariant cfg env (CheckedExecution.sourceContext env)
      (result.close records) cursor := by
  have baseFree : IndexScope.absent binder cfg.base = true := by
    have h := result.hygiene
    simp only [hygienic, Bool.and_eq_true_iff] at h
    exact h.1.1.1.1.2
  have evaluated (index : IdxExpr) :
      env.eval (CallSubstitution.index [(binder, result.lower)] index) =
        (EnvironmentTransport.bind env binder (env.eval result.lower)).eval index :=
    CallSubstitution.index_eval env [(binder, result.lower)] index
  refine ⟨?_, ⟨⟨?_, rfl, ?_, ports⟩, tracked, rfl⟩,
    valid.exact.family, valid.exact.dataFamily, ?_, ?_, ?_, ?_, valid.exact.names⟩
  · simpa only [Result.close, evaluated] using valid.bound
  · funext name; exact SourceScope.scalar_lookup _ _
  · simpa only [LoopBinderContext.eval_free env binder _ _ baseFree] using
      valid.exact.bindings.scope.placement
  · simpa only [Result.close, evaluated] using valid.exact.recordCeiling
  · simpa only [Result.close, evaluated] using valid.exact.physicalFloor
  · simpa only [Result.close, evaluated] using valid.exact.syndromeFloor
  · simpa only [Result.close, evaluated] using valid.exact.recordFloor

noncomputable def Result.decoding (result : Result cfg state serial binder lo hi source)
    (env : Environment) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets (result.body.output.budget + 2) fuel
      (LocalLowering.targetContext cfg env) result.program.spine
      (CompiledLoopSyntax.tree cfg env binder result.lower result.upper result.body.output) :=
  CompiledLoopSyntax.decoding cfg env binder result.lower result.upper result.body.output
    gadgets fuel

theorem Result.correct (result : Result cfg state serial binder lo hi source)
    (env : Environment) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (decls : List (String × String × Nat)) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.body.output.Conditions cfg
      (EnvironmentTransport.bind env binder (env.eval result.lower)) decls)
    (fresh : ChoiceSpine.Fresh (EnvironmentTransport.bind env binder (env.eval result.lower)))
    (nonempty : before ≠ [])
    (valid : ∀ c ∈ before, SparseInvariant cfg env (CheckedExecution.sourceContext env) state c)
    (records : List RecordFamilies.Export)
    (tracked : ∀ c ∈ before, RecordFamilies.Tracks env records c.records) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg env binder result.lower result.upper result.body.output))
      after ∧ ∀ c ∈ after, FamilySparseContext.Invariant cfg env
        (CheckedExecution.sourceContext env) (result.close records) c := by
  have incoming := fun c member ↦ enter cfg state binder (env.eval result.lower) env c
    result.hygiene (valid c member)
  obtain ⟨after, replay, invariants, histories⟩ := RecursiveChoice.correct cfg state serial source
    result.body result.accepted (EnvironmentTransport.bind env binder (env.eval result.lower))
    (CheckedExecution.sourceContext
      (EnvironmentTransport.bind env binder (env.eval result.lower))) decls gadgets fuel before
    positive rounds conditions fresh nonempty incoming
  let cursors := fun i : Nat ↦ if i = 0 then before else after
  have steps : ∀ i < env.eval result.upper - env.eval result.lower,
      ContextHistory.Branches
        (CompiledLoopIterations.environment env binder (env.eval result.lower) i)
        state result.body.after (cursors i) (cursors (i + 1)) := by
    intro i inside
    have zero : i = 0 := by rw [result.count env] at inside; omega
    subst i
    simpa only [cursors, CompiledLoopIterations.environment, Nat.add_zero, ↓reduceIte]
      using histories
  refine ⟨after, ?_, ?_⟩
  · have retained := CompiledLoopSyntax.source_range cfg env binder lo hi
      result.lower result.upper result.lower_ok result.upper_ok gadgets fuel decls source
      result.body.output cursors (by
        intro i inside
        have zero : i = 0 := by rw [result.count env] at inside; omega
        subst i
        simpa only [cursors, CompiledLoopIterations.environment, CompiledLoopIterations.context,
          Nat.add_zero, ↓reduceIte] using replay)
    simpa only [result.count env, cursors, ↓reduceIte] using retained
  · intro c member
    apply result.exit env c records (invariants c member)
    · have ports := LoopPortContext.summary_tracks
        (CompiledLoopIterations.environment env binder (env.eval result.lower)) env
        result.lower result.upper state result.body.after cursors steps state.bindings.ports
        (by simpa only [cursors, ↓reduceIte] using
          (fun c member ↦ (valid c member).exact.bindings.scope.ports)) c
        (by simpa only [result.count env, cursors, ↓reduceIte] using member)
      exact ports
    · exact CompiledLoopRecords.returned env binder result.lower result.upper state
        result.body.after cursors steps records
        (by simpa only [cursors, ↓reduceIte] using tracked) c
        (by simpa only [result.count env, cursors, ↓reduceIte] using member)

#verify_clean Result.count
#verify_clean enter
#verify_clean Result.exit
#verify_clean Result.decoding
#verify_clean Result.correct

end FormalRV.Compile.SingleTripLoop
