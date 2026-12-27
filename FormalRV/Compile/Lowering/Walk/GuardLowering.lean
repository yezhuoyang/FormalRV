import FormalRV.Compile.Lowering.Walk.Local.LocalGuardContext
import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringStructure
import FormalRV.Compile.Target.TargetContinuation

/-!
# Lowering of a retained runtime guard

This module constructs a retained runtime block guard and its branch join from accepted local body lowering:
`lower` produces a `Result` with its program `Result.program`, and `lowerThen` adds a continuation. `correct`
returns a `Receipt` in which the body receipt, both exit branches and their joined invariant are compiler
conclusions, and `correct_then` compiles the continuation against a single context valid for both guard
outcomes; `resource_windows` and `target_derivation` give the resource and target facts. The guard retains the
full body; recursive guard, loop and call lowering is separate.
-/

namespace FormalRV.Compile.GuardLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State Invariant)
open GuardedPreparationCursor (Cursor)

structure Result where
  index : IdxExpr
  band : Band
  inside : LocalLowering.Result

def lower (cfg : Config) (state : State) (site : CSite) (body : QParamPPMAST) :
    Except Unit Result := do
  let some index := SourceIndex.lower site.idx | .error ()
  let some band ← SymbolicRecordLookup.resolve site.reg index state.bindings.records | .error ()
  let inside ← LocalLowering.lower cfg state body
  return ⟨index, band, inside⟩

def Result.after (state : State) (result : Result) : State :=
  LocalLowering.closeGuard state result.inside.after

def Result.program (cfg : Config) (result : Result) : Prog :=
  .guard [.bits .cRec result.band 0] (result.inside.program cfg)

def Result.branch (cfg : Config) (env : Environment) (result : Result) :
    GuardedTargetExecution.Action :=
  .guard [result.band.at env] (GuardedTargetExecution.sequence (result.inside.actions cfg env))

theorem inputs (accepted : lower cfg state site body = .ok result) :
    SourceIndex.lower site.idx = some result.index ∧
    SymbolicRecordLookup.resolve site.reg result.index state.bindings.records =
      .ok (some result.band) ∧ LocalLowering.lower cfg state body = .ok result.inside := by
  cases hi : SourceIndex.lower site.idx with
  | none => simp [lower, hi] at accepted
  | some index =>
      cases hb : SymbolicRecordLookup.resolve site.reg index state.bindings.records with
      | error error => simp [lower, hi, hb, Except.bind, Bind.bind] at accepted
      | ok selected =>
          cases selected with
          | none => simp [lower, hi, hb, Except.bind, Bind.bind] at accepted
          | some band =>
              cases hl : LocalLowering.lower cfg state body with
              | error error => simp [lower, hi, hb, hl, Except.bind, Bind.bind] at accepted
              | ok inside =>
                  have eq : result = ⟨index, band, inside⟩ := by
                    simpa [lower, hi, hb, hl, Except.bind, Bind.bind, Except.pure, Pure.pure]
                      using! accepted.symm
                  subst result
                  exact ⟨rfl, hb, rfl⟩

def target_derivation (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (result : Result) :
    TargetComposition.Derivation gadgets (result.inside.items.length + 2) fuel
      (LocalLowering.targetContext cfg env) (result.program cfg).spine
      (.seq (result.branch cfg env) .skip) := by
  apply TargetComposition.Derivation.guard
  · simp [TargetExecution.Context.selector, LocalLowering.targetContext, ZeroFrame.band,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  · simpa only [LocalLowering.program_spine] using!
      LocalLowering.target_derivation cfg env gadgets fuel result.inside
  · exact .nil

structure Receipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (site : CSite) (body : QParamPPMAST) (before : List Cursor)
    (result : Result) where
  after : List Cursor
  sourceProof : SourceComposition.Derivation cfg.code decls gadgets fuel ctx (.cond site body)
    before [result.branch cfg env] after
  invariant : ∀ c ∈ after, Invariant cfg env ctx (result.after state) c

/-- The body receipt, both exit branches and their joined invariant are compiler conclusions. -/
noncomputable def correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (site : CSite) (body : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state site body = .ok result)
    (conditions : result.inside.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls gadgets fuel state site body before result := by
  obtain ⟨indexed, selected, lowered⟩ := inputs accepted
  let inside := LocalLowering.lower_correct cfg env ctx decls gadgets fuel state body before
    result.inside positive rounds lowered conditions valid
  have extension := LocalLowering.growth cfg env state body result.inside lowered
  have windows := LocalLowering.resource_windows cfg env state body result.inside lowered
  refine ⟨inside.after ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c
    (GuardedExecutionSimulation.reservations
      (GuardedTargetExecution.sequence (result.inside.actions cfg env)))), ?_, ?_⟩
  · apply SourceComposition.Derivation.guard
    · simpa only [LocalLowering.action_spine] using! inside.derivation
    · intro c member
      rw [(valid c member).index site.idx result.index indexed]
      exact (valid c member).selector site.reg result.index result.band selected
  · intro c member
    rcases List.mem_append.mp member with member | member
    · exact (inside.invariant c member).close_taken extension
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      simpa only [LocalLowering.emitted_reservations] using!
        (valid original originalMember).close_skipped extension windows.ordered

theorem resource_windows (accepted : lower cfg state site body = .ok result) :
    ReservationTraversal.Windows (LocalLowering.bases env state)
      (LocalLowering.bases env (result.after state))
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (result.branch cfg env))) := by
  have checked := LocalLowering.resource_windows cfg env state body result.inside
    (inputs accepted).2.2
  simpa only [Result.branch, GuardedTargetExecution.atoms, LocalLowering.emitted_bands,
    Result.after, LocalLowering.closeGuard, LocalLowering.bases] using! checked

def lowerThen (cfg : Config) (state : State) (site : CSite) (body tail : QParamPPMAST) :
    Except Unit (Result × LocalLowering.Result) := do
  let guarded ← lower cfg state site body
  let ending ← LocalLowering.lower cfg (guarded.after state) tail
  return (guarded, ending)

theorem then_inputs (accepted : lowerThen cfg state site body tail = .ok output) :
    lower cfg state site body = .ok output.1 ∧
      LocalLowering.lower cfg (output.1.after state) tail = .ok output.2 := by
  cases hg : lower cfg state site body with
  | error error => simp [lowerThen, hg, Except.bind, Bind.bind] at accepted
  | ok guarded =>
      cases ht : LocalLowering.lower cfg (guarded.after state) tail with
      | error error => simp [lowerThen, hg, ht, Except.bind, Bind.bind] at accepted
      | ok ending =>
          have eq : output = (guarded, ending) := by
            simpa [lowerThen, hg, ht, Except.bind, Bind.bind, Except.pure, Pure.pure]
              using! accepted.symm
          subst output
          exact ⟨rfl, ht⟩

structure ContinuationReceipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (site : CSite) (body tail : QParamPPMAST) (before : List Cursor)
    (output : Result × LocalLowering.Result) where
  after : List Cursor
  sourceProof : SourceComposition.Derivation cfg.code decls gadgets fuel ctx
    (.app (.cond site body) tail) before
    ([output.1.branch cfg env] ++ output.2.actions cfg env) after
  invariant : ∀ c ∈ after, Invariant cfg env ctx output.2.after c

/-- The continuation compiles against a single context proved valid for both guard outcomes. -/
noncomputable def correct_then (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (site : CSite) (body tail : QParamPPMAST) (before : List Cursor)
    (output : Result × LocalLowering.Result) (positive : 0 < cfg.code.k)
    (rounds : 0 < cfg.code.d) (accepted : lowerThen cfg state site body tail = .ok output)
    (guardConditions : output.1.inside.Conditions cfg env decls)
    (tailConditions : output.2.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    ContinuationReceipt cfg env ctx decls gadgets fuel site body tail before output := by
  obtain ⟨hg, ht⟩ := then_inputs accepted
  let guarded := correct cfg env ctx decls gadgets fuel state site body before output.1
    positive rounds hg guardConditions valid
  let ending := LocalLowering.lower_correct cfg env ctx decls gadgets fuel
    (output.1.after state) tail guarded.after output.2 positive rounds ht tailConditions
    guarded.invariant
  exact ⟨ending.after, .seq guarded.sourceProof ending.derivation, ending.invariant⟩

noncomputable def then_target_derivation (cfg : Config) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (output : Result × LocalLowering.Result) :
    TargetComposition.Derivation gadgets
      ((output.1.inside.items.length + 2) + (output.2.items.length + 1)) fuel
      (LocalLowering.targetContext cfg env)
      (Prog.seq (output.1.program cfg) (output.2.program cfg)).spine
      (TargetContinuation.attach (.seq (output.1.branch cfg env) .skip)
        (GuardedTargetExecution.sequence (output.2.actions cfg env))) := by
  simpa only [Prog.spine, LocalLowering.program_spine] using!
    TargetContinuation.append (target_derivation cfg env gadgets fuel output.1)
      (LocalLowering.target_derivation cfg env gadgets fuel output.2)

#verify_clean inputs
#verify_clean target_derivation
#verify_clean correct
#verify_clean resource_windows
#verify_clean then_inputs
#verify_clean correct_then
#verify_clean then_target_derivation

end FormalRV.Compile.GuardLowering
