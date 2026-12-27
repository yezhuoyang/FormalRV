import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlFraming
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopExitState

/-!
# Body framing through a retained range

This module lifts body framing through a retained range: `construct` builds a `Certificate` for the retained
loop `tree` from per-iteration framing (`sequence_related`). The frame is captured before the loop variable is
bound, and `bound_context` uses the compiler's offset-freedom check to prove it agrees with each iteration's
offsets.
-/

namespace FormalRV.Compile.CallRangeFraming

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open CallAtomicCorrespondence (context)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)

theorem bound_context (env : Environment) (offset : ProgramRelocation.Offsets)
    (binder : String) (value : Nat) (free : ScopedLoopExitState.offsetFree binder offset = true) :
    context (EnvironmentTransport.bind env binder value) offset =
      { context env offset with environment := EnvironmentTransport.bind env binder value } := by
  obtain ⟨⟨⟨physical, record⟩, syndrome⟩, logical⟩ :=
    (by simpa only [ScopedLoopExitState.offsetFree, Bool.and_eq_true] using! free)
  simp only [context, CallLocalOperands.frame,
    LoopBinderContext.eval_free env binder value offset.physical physical,
    LoopBinderContext.eval_free env binder value offset.logical logical,
    LoopBinderContext.eval_free env binder value offset.syndrome syndrome,
    LoopBinderContext.eval_free env binder value offset.record record]

structure Certificate (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : List Gadget) (budget fuel : Nat) (env : Environment)
    (offset : ProgramRelocation.Offsets) (input : List Prog) (source : Action) where
  tree : Action
  decoding : TargetComposition.Derivation gadgets budget fuel (context env offset) input tree
  compatible : List.Forall₂ (TargetReplayTransport.Relates code decls) (spine source) (spine tree)

variable {code : CodeBlock}

theorem sequence_related {left right : Nat → Action} (indices : List Nat)
    (same : ∀ i ∈ indices, List.Forall₂ (TargetReplayTransport.Relates code decls)
      (spine (left i)) (spine (right i))) :
    List.Forall₂ (TargetReplayTransport.Relates code decls)
      (spine (GuardedTargetExecution.sequence (indices.map left)))
      (spine (GuardedTargetExecution.sequence (indices.map right))) := by
  simp only [ParametricExpansion.spine_sequence]
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact List.rel_append (same i (by simp)) (ih (fun j h ↦ same j (by simp [h])))

def tree (env : Environment) (binder : String) (lo hi : IdxExpr)
    (body : Environment → Action) : Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi - env.eval lo)).map
    (fun i ↦ body (EnvironmentTransport.bind env binder (env.eval lo + i))))) .skip

noncomputable def construct (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : List Gadget) (budget fuel : Nat) (env : Environment)
    (offset : ProgramRelocation.Offsets) (input : List Prog) (source : Environment → Action)
    (binder : String) (lo hi : IdxExpr)
    (free : ScopedLoopExitState.offsetFree binder offset = true)
    (inside : ∀ env, Certificate code decls gadgets budget fuel env offset input (source env)) :
    Certificate code decls gadgets (budget + 2) fuel env offset
      [.forRange binder lo hi (ScopedControlLowering.pack input)]
      (tree env binder lo hi source) := by
  refine ⟨tree env binder lo hi (fun e ↦ (inside e).tree), ?_, ?_⟩
  · apply TargetComposition.Derivation.range
      (fun i ↦ (inside (EnvironmentTransport.bind env binder (env.eval lo + i))).tree)
    · intro i bound
      have d := (inside (EnvironmentTransport.bind env binder (env.eval lo + i))).decoding
      rw [bound_context env offset binder (env.eval lo + i) free] at d
      rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized d]
      exact TargetContinuation.budget d 1
    · exact .nil
  · simp only [tree, spine, List.append_nil]
    exact sequence_related _ (fun i _ ↦ (inside _).compatible)

#verify_clean bound_context
#verify_clean sequence_related
#verify_clean construct

end FormalRV.Compile.CallRangeFraming
