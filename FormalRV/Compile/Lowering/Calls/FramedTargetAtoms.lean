import FormalRV.Compile.Target.TargetCallFrame
import FormalRV.Compile.Target.TargetComposition
import FormalRV.Compile.Lowering.Resources.ResourceFrame

/-!
# Atomic target decoding under enclosing call frames

This module proves that atomic target decoding survives arbitrary enclosing call frames: `selector`,
`selectors`, `primitive` and `preparation` relate decoding under `reframe outer ctx` to decoding under `ctx`.
The witnesses come from the actual decoder, and delivery checks and malformed selector refusals remain part of
that decoder. Measurements are handled separately using their retained raw protocol.
-/

namespace FormalRV.Compile.FramedTargetAtoms

open FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal TargetCallFrame
open GuardedTargetExecution (Action)

theorem selector (ctx : TargetExecution.Context) (outer : CallFrame) (s : CSel) :
    (reframe outer ctx).selector s =
      (ctx.selector s).map (ResourceFrame.band outer.record) := by
  cases s with
  | bits reg band depth =>
      cases reg <;> simp [TargetExecution.Context.selector, reframe, FrameComposition.combine,
        ResourceFrame.band, offsetBand, Band.at, Environment.eval,
        nexpr_eval, Nat.add_assoc, Except.map]
  | seam => rfl
  | src _ _ => rfl
  | not _ => rfl

theorem selectors (ctx : TargetExecution.Context) (outer : CallFrame) (ss : List CSel) :
    ss.mapM (reframe outer ctx).selector =
      (ss.mapM ctx.selector).map (List.map (ResourceFrame.band outer.record)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.mapM_cons, selector, ih]
      cases ctx.selector s <;> cases ss.mapM ctx.selector <;> rfl

theorem primitive (ctx : TargetExecution.Context) (outer : CallFrame) (instruction : Stmt)
    (kind : TargetComposition.Primitive instruction)
    (accepted : GuardedTargetExecution.atomic ctx [.stmt instruction] = .ok head) :
    ∃ result : Action, GuardedTargetExecution.atomic (reframe outer ctx)
      [.stmt instruction] = .ok result := by
  cases kind with
  | rotation spec => exact ⟨_, rfl⟩
  | frame factors => exact ⟨_, rfl⟩
  | conditional ss factors =>
      cases ss with
      | nil => simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
                Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw,
                Functor.map, Except.map] at accepted
      | cons s ss =>
          cases ss with
          | cons next rest =>
              simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
                Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw,
                Functor.map, Except.map] at accepted
          | nil =>
              cases selected : ctx.selector s with
              | error message =>
                  simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
                    selected, Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw,
                    Functor.map, Except.map] at accepted
              | ok pair =>
                  refine ⟨.atom (.conditional (ResourceFrame.band outer.record pair)
                    ((reframe outer ctx).target factors)), ?_⟩
                  simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
                    selector, selected, Except.bind, Bind.bind, Except.pure, Pure.pure,
                    Functor.map, Except.map]

theorem preparation (ctx : TargetExecution.Context) (outer : CallFrame) (band : Band)
    (delivery : Stmt) (accepted : GuardedTargetExecution.atomic ctx
      [.stmt (.alloc .logical band), .stmt delivery] = .ok head) :
    ∃ result : Action, GuardedTargetExecution.atomic (reframe outer ctx)
      [.stmt (.alloc .logical band), .stmt delivery] = .ok result := by
  cases delivery <;>
    simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw] at accepted ⊢
  case prepState state destination =>
    cases state <;>
      simp [Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw] at accepted ⊢
    split at accepted <;> simp_all [reframe]
    rename_i values equation
    split at equation <;> simp_all
  case magic species count destination =>
    cases species <;> cases destination <;>
      simp [Except.bind, Bind.bind, Except.pure, Pure.pure, MonadExceptOf.throw,
        Functor.map, Except.map] at accepted ⊢
    all_goals
      split at accepted <;> simp_all [reframe]
      rename_i values equation
      split at equation <;> simp_all

#verify_clean selector
#verify_clean selectors
#verify_clean primitive
#verify_clean preparation

end FormalRV.Compile.FramedTargetAtoms
