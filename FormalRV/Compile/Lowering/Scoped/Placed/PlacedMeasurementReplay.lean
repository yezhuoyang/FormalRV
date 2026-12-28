import FormalRV.Compile.Lowering.Scoped.Placed.PlacedParentCount
import FormalRV.Compile.Lowering.Scoped.ScopedMeasurementReplay

/-!
# Measurement replay from placed allocation readiness

This module derives measurement replay from placed allocation readiness. The emitted merge, syndrome
extraction, decode and split use the exact scoped parent count without requiring imported root
reservations to precede the outer offset; the existing operand and code checks are retained. Its
theorems `checked`, `matched` and `ordinary` cover a lowered `measP` leaf.
-/

namespace FormalRV.Compile.PlacedMeasurementReplay

open FormalRV.QParamPPM
open TranslationValidation (Environment)

theorem checked (result : ScopedLeafEmission.Result cfg caller position (.measP source destination))
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller)
    (decls : List (String × String × Nat)) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (nonempty : result.surgery.factors ≠ [])
    (declared : (LocalLowering.typeName result.surgery.factors, cfg.code.name,
      result.surgery.factors.length) ∈ decls)
    (commuting : (TranslationValidation.groundTarget env
      (LogicalRelocation.target offset.logical above result.surgery.factors)).Pairwise
        TranslationValidation.factorsCommute)
    (logical : ∀ f ∈ result.surgery.factors, env.eval f.logical < cfg.code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla,
      old.2 ≤ env.eval (.add offset.physical position.physical))
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval (.add offset.record position.record))
    (priorSyndrome : ∀ old ∈ env.usedSyndrome,
      old.2 ≤ env.eval (.add offset.syndrome position.syndrome)) :
    (ProgramRelocation.protocol offset above
      (ScopedLeafEmission.protocol cfg (ScopedRecursiveContext.entry caller position)
        result.surgery.factors)).check cfg.code decls env = true := by
  apply RelocatedSurgery.checked cfg.code result.surgery.factors _ _ position.physical
    position.syndrome position.record (LogicalRelocation.width cfg.code result.surgery.factors)
    offset above env decls positive rounds nonempty declared commuting logical
  · change env.eval (ScopedParentCount.count [] result.surgery.factors) *
      (cfg.code.d * cfg.code.stabs.length) = _
    rw [PlacedParentCount.parents result.surgery env offset.logical above ready data, Nat.mul_assoc]
  · exact priorPhysical
  · exact priorRecord
  · exact priorSyndrome

theorem matched (result : ScopedLeafEmission.Result cfg before.position.bindings
      before.position.position (.measP source destination))
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ScopedMeasurementReplay.Conditions cfg env offset above decls
      result.surgery.factors) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.measP source destination))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (ScopedCursorContext.update result offset above env cursor) := by
  obtain ⟨target, index, lowered, indexed, operation⟩ := ScopedLeafEmission.measurement_shape result
  have targetEq : result.surgery.factors = target :=
    Except.ok.inj (result.surgery.accepted.symm.trans lowered)
  have sourceIndex := valid.scope.index env ctx cursor cfg.base _ destination.idx index indexed
  have protocol := checked result offset above env ready decls data positive rounds
    conditions.nonempty conditions.declared conditions.commuting
    (ScopedMeasurementReplay.logical cfg positive env before.position.bindings.ports source
      result.surgery.factors result.surgery.accepted)
    resources.physicalFloor resources.recordFloor resources.syndromeFloor
  rw [targetEq] at protocol
  simp only [ScopedCursorContext.update, operation, ScopedLeafSyntax.action]
  rw [← sourceIndex]
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.measP
  · apply (TranslationValidation.Protocol.check_iff _ _ _ _).mpr
    apply ZeroFrame.valid env "LogicalAncilla" _ cfg.code decls
      (resources.names before.position.position.serial)
    exact (TranslationValidation.Protocol.check_iff _ _ _ _).mp protocol
  · simp only [RelocatedSurgerySyntax.decoded, ValidationTraversal.CallFrame.protocol,
      ZeroFrame.target]
    apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base
      (before.position.bindings.ports.map (ScopedPortRelocation.move offset.logical above))
      valid.scope valid.family source
    rw [valid.data, ScopedPortRelocation.list_move]
    change Except.map _ (ScopedLeafLowering.factors cfg before.position.bindings.ports source) = _
    rw [lowered]
    rfl
  · exact ScopedResourceContext.fresh resources above target rounds

theorem ordinary (result : ScopedLeafEmission.Result cfg before.position.bindings
      before.position.position (.meas qubit destination))
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ScopedMeasurementReplay.Conditions cfg env offset above decls
      (ScopedMeasurementReplay.asPauli result).surgery.factors) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.meas qubit destination))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (ScopedCursorContext.update result offset above env cursor) := by
  have h := matched (ScopedMeasurementReplay.asPauli result) valid resources ready data positive
    rounds conditions
  obtain ⟨target, index, _, indexed, operation⟩ :=
    ScopedLeafEmission.measurement_shape (ScopedMeasurementReplay.asPauli result)
  change result.op = .measure target .c index at operation
  have sourceIndex := valid.scope.index env ctx cursor cfg.base _ destination index indexed
  simp only [ScopedMeasurementReplay.asPauli, ScopedCursorContext.update, operation,
    ScopedLeafSyntax.action, ← sourceIndex] at h ⊢
  cases h with
  | ordinary h =>
      cases h with
      | measP protocol factors fresh => exact .ordinary (.meas protocol factors fresh)

#verify_clean checked
#verify_clean matched
#verify_clean ordinary

end FormalRV.Compile.PlacedMeasurementReplay
