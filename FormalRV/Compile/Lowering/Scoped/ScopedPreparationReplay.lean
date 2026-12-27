import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceContext

/-!
# Matcher of relocated state delivery

This module proves `matched`: accepted source preparation constructs the matcher for the actual relocated
state delivery, deriving its source index, allocation band and updated active ports (`shape`).
-/

namespace FormalRV.Compile.ScopedPreparationReplay

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedCursorContext (Invariant update)

theorem shape (result : ScopedLeafEmission.Result cfg caller position (.prepMagic species source)) :
    ∃ index, SourceIndex.lower source = some index ∧ result.op = .prepare species index := by
  have accepted := result.accepted
  cases indexed : SourceIndex.lower source with
  | none => simp [ScopedLeafLowering.leaf, indexed] at accepted
  | some index =>
      exact ⟨index, rfl, by
        simpa [ScopedLeafLowering.leaf, indexed, Except.pure, Pure.pure] using! accepted.symm⟩

theorem matched (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position (.prepMagic species source))
    (valid : Invariant cfg offset above env ctx before cursor) (positive : 0 < cfg.code.k) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.prepMagic species source))
      (ScopedLeafSyntax.action cfg
        (ScopedRecursiveContext.entry before.position.bindings before.position.position)
        offset above env result.op) cursor (update result offset above env cursor) := by
  obtain ⟨index, indexed, operation⟩ := shape result
  have sourceIndex := valid.scope.index env ctx cursor cfg.base _ source index indexed
  have emitted : ScopedLeafSyntax.action cfg
      (ScopedRecursiveContext.entry before.position.bindings before.position.position)
      offset above env (.prepare species index) =
        .preparation species cursor.family (cursor.band species) := by
    change TargetExecution.Action.preparation species "LogicalAncilla"
      (env.eval offset.logical + env.eval before.position.bindings.next,
        env.eval offset.logical + (env.eval before.position.bindings.next +
          PreparationExecution.arity species)) =
      .preparation species cursor.family
        (cursor.reserved, cursor.reserved + PreparationExecution.arity species)
    rw [← Nat.add_assoc, valid.reserved, valid.family]
  rw [operation, emitted]
  simpa only [update, operation, sourceIndex] using!
    GuardedPreparationCursor.true_matches cursor cfg.code decls ctx species source positive

#verify_clean shape
#verify_clean matched

end FormalRV.Compile.ScopedPreparationReplay
