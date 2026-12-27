import FormalRV.Compile.Lowering.Scoped.ScopedMeasurementReplay

/-!
# Source matcher of accepted frame operands and selectors

This module shows that accepted frame operands and producer-tagged conditional selectors determine the source
matcher after placement (`factors`, `frame`, `conditional`). No semantic operand or selector equality is a
theorem input.
-/

namespace FormalRV.Compile.ScopedFrameReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (LTarget)
open ScopedCursorContext (Invariant update)

theorem factors (valid : Invariant cfg offset above env ctx before cursor)
    (positive : 0 < cfg.code.k) (source : List PFactorS) (target : LTarget)
    (accepted : ScopedLeafLowering.factors cfg before.position.bindings.ports source = .ok target) :
    ExecutionMatch.groundSource cfg.code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env
        (LogicalRelocation.target offset.logical above target)) := by
  apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base
    (before.position.bindings.ports.map (ScopedPortRelocation.move offset.logical above))
    valid.scope valid.family source
  rw [valid.data, ScopedPortRelocation.list_move]
  change Except.map _ (ScopedLeafLowering.factors cfg before.position.bindings.ports source) = _
  rw [accepted]
  rfl

theorem frame (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position (.frameP source))
    (valid : Invariant cfg offset above env ctx before cursor) (positive : 0 < cfg.code.k) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.frameP source))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (update result offset above env cursor) := by
  have accepted := result.accepted
  cases lowered : ScopedLeafLowering.factors cfg before.position.bindings.ports source with
  | error message => simp [ScopedLeafLowering.leaf, lowered, Except.bind, Bind.bind] at accepted
  | ok target =>
      have operation : result.op = .frame target := by
        simpa [ScopedLeafLowering.leaf, lowered, Except.bind, Bind.bind, Except.pure, Pure.pure]
          using! accepted.symm
      simp only [operation, update, ScopedLeafSyntax.action]
      exact .ordinary (.frame (factors valid positive source target lowered))

theorem conditional (result : ScopedConditional.Result cfg before.position.bindings.ports
    before.records.exports site source)
    (valid : Invariant cfg offset above env ctx before cursor) (positive : 0 < cfg.code.k) :
    DynamicPreparationMatch.Matched cfg.code decls (.guard ctx site (.leaf ctx (.frameP source)))
      ((result.move offset above).action env) cursor cursor := by
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.conditional
  · rw [valid.scope.index env ctx cursor cfg.base _ site.idx result.index result.indexed]
    exact ScopedRecordContext.selected env offset.record above before.records cursor.records
      valid.records site.reg result.index result.pair result.selected
  · exact factors valid positive source result.target result.lowered

#verify_clean factors
#verify_clean frame
#verify_clean conditional

end FormalRV.Compile.ScopedFrameReplay
