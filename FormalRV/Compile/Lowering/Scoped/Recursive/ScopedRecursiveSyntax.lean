import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveLowering

/-!
# Exact decoding of the recursive scoped output

This module defines the exact decoding `Lowered.decoding` of the recursive scoped output, with `loop_decoding`
for parameter choices, and proves that it expands to the lowering tree (`Lowered.expands`, `selected_spine`).
Every parameter choice retains its own complementary loops, and their bodies decode in the actual
binder-extended environment.
-/

namespace FormalRV.Compile.ScopedRecursiveLowering

open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ChoiceSpine (yesName noName)
open RecursiveChoice (loopTree)

noncomputable def loop_decoding (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (name : String) (bound : IdxExpr)
    (inside : ∀ env, TargetComposition.Derivation gadgets d.budget fuel
      (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above))
      (d.tree offset above env)) :
    TargetComposition.Derivation gadgets (d.budget + 2) fuel (CheckedExecution.targetContext env)
      (ScopedChoiceSyntax.loop
        (output.instructions.map (ProgramRelocation.program offset above)) name bound).spine
      (loopTree env name (env.eval bound) (d.tree offset above)) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ d.tree offset above (EnvironmentTransport.bind env name i))
  · intro i member
    have receipt := inside (EnvironmentTransport.bind env name i)
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    simpa only [CheckedExecution.targetContext, EnvironmentTransport.bind, Environment.eval,
      nexpr_eval, Nat.zero_add] using! TargetContinuation.budget receipt 1
  · exact .nil

noncomputable def Lowered.decoding (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets d.budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above))
      (d.tree offset above env) :=
  by
    induction d generalizing env with
    | basic body => exact body.decoding offset above env gadgets fuel
    | embed indexed body ih => exact ih env
    | seq a b ia ib =>
        simpa only [List.map_append] using! TargetContinuation.append (ia env) (ib env)
    | guard indexed selected body ih | familyGuard scope indexed selected body ih =>
        simp only [guarded, ScopedControlLowering.guarded, List.map_cons, List.map_nil,
          ProgramRelocation.program]
        apply TargetComposition.Derivation.guard
        · simp [ProgramRelocation.selector, ProgramRelocation.Offsets.classical,
            ScopedRecordOrigins.movePair, CheckedExecution.targetContext,
            TargetExecution.Context.selector, ZeroFrame.band, Except.pure, Pure.pure,
            Except.bind, Bind.bind]
        · rw [ScopedControlLowering.pack_move, ScopedControlLowering.pack_spine,
            ScopedControlLowering.normalized (ih env)]
          exact TargetContinuation.budget (ih env) 1
        · exact .nil
    | @choice cfg depth serial before predicate index first second a b indexed left right ia ib =>
        simpa only [ScopedRecursiveLowering.choice, ScopedChoiceSyntax.loop,
          List.map_cons, List.map_nil,
          ProgramRelocation.program, ScopedControlLowering.pack_move,
          Prog.spine, List.singleton_append] using!
          TargetContinuation.append
            (loop_decoding left offset above env gadgets fuel (yesName serial) index ia)
            (loop_decoding right offset above env gadgets fuel (noName serial)
              (.sub (.lit 1) index) ib)

theorem Lowered.expands (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (budget fuel : Nat) (enough : d.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above)) =
        .ok (d.tree offset above env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (d.decoding offset above env gadgets 0).expands

theorem selected_spine (env : Environment) (serial : Nat) (index : IdxExpr)
    (first second : Environment → GuardedTargetExecution.Action) (selected : Bool)
    (count : env.eval index = if selected then 1 else 0) :
    DynamicPreparationMatch.spine (TargetContinuation.attach
      (loopTree env (yesName serial) (env.eval index) first)
      (loopTree env (noName serial) (1 - env.eval index) second)) =
      DynamicPreparationMatch.spine
        (if selected then first (ChoiceSyntax.selectedEnvironment env
          (yesName serial) (noName serial) selected) else second
          (ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial) selected)) := by
  cases selected <;> simp [count, loopTree, TargetContinuation.spine_attach,
    DynamicPreparationMatch.spine, GuardedTargetExecution.sequence,
    ChoiceSyntax.selectedEnvironment]

#verify_clean loop_decoding
#verify_clean Lowered.decoding
#verify_clean Lowered.expands
#verify_clean selected_spine

end FormalRV.Compile.ScopedRecursiveLowering
