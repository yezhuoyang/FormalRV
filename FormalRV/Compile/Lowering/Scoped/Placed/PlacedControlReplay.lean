import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlSyntax

/-!
# Placed allocation readiness through guards and embeddings

This module proves that placed allocation readiness survives retained runtime guards and embeddings
(`guard_ready`, `control_ready`) and builds the control replay `replay` from it. The replay
induction uses the actual reservation frontier even for an unrelocated root continuation.
-/

namespace FormalRV.Compile.PlacedControlReplay

open ScopedControlLowering (Lowered)
open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (spine)

variable {before after : ScopedSequenceRecords.State}

theorem guard_ready
    (ready : PlacedAllocation.Ready env base above after.position.bindings)
    (shape : after.position.bindings.ports = newer ++ before.position.bindings.ports)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above
      (ScopedGuardReturn.close before after).position.bindings :=
  ⟨(ScopedGuardReturn.allocated (ready.allocated fresh) shape).covered,
    ready.separated, ready.room⟩

theorem control_ready (d : Lowered cfg depth before source output)
    (ready : PlacedAllocation.Ready env base above before.position.bindings)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above output.after.position.bindings := by
  induction d with
  | sequence body => exact PlacedSequenceReplay.ready body ready fresh
  | embed indexed body ih => exact ih ready fresh
  | seq a b ia ib => exact ib (ia ready fresh) fresh
  | guard indexed selected body ih =>
      obtain ⟨_, shape⟩ := body.ports
      exact guard_ready (ih ready fresh) shape fresh

noncomputable def replay (d : Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx source cursors
      (spine (d.tree offset above env)) (d.execute offset above env cursors) := by
  induction d generalizing cursors ctx with
  | sequence body =>
      exact PlacedSequenceReplay.replay body cursors valid resources ready fresh data
        positive rounds
        conditions
  | embed indexed body ih =>
      exact .embed (ih (ctx := ctx.embedded _) cursors
        (fun c member ↦ ScopedEmbeddingContext.enter (valid c member) indexed)
        (fun c member ↦ ScopedEmbeddingContext.resources_enter (resources c member) _)
        ready fresh data positive rounds conditions)
  | seq a b ia ib =>
      exact TargetContinuation.source_sequence
        (ia cursors valid resources ready fresh data positive rounds conditions.1)
        (ib _ (a.contexts cursors valid fresh rounds) (a.resources cursors resources above)
          (control_ready a ready fresh) fresh data positive rounds conditions.2)
  | guard indexed selected body ih =>
      apply SourceComposition.Derivation.guard
        (ih cursors valid resources ready fresh data positive rounds conditions)
      intro c member
      rw [(valid c member).scope.index _ _ _ _ _ _ _ indexed]
      exact ScopedRecordContext.selected _ _ _ _ _ (valid c member).records _ _ _ selected

#verify_clean guard_ready
#verify_clean control_ready
#verify_clean replay

end FormalRV.Compile.PlacedControlReplay
