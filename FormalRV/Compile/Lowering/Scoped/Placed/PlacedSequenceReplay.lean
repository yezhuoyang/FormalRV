import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceConditions
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedMeasurementReplay
import FormalRV.Compile.Execution.Dynamic.DynamicReplayProducer

/-!
# Sequence replay with placed allocation readiness

Sequence replay propagates readiness of the actual placed allocation bands. This module is the common proof
for nested-region callers and unrelocated root continuations: `leaf_ready` and `ready` carry readiness through
a leaf and a lowered sequence, `leaf_matched` matches a leaf, and `replay` builds the sequence replay. Neither
intermediate readiness nor the resulting replay is supplied by the caller.
-/

namespace FormalRV.Compile.PlacedSequenceReplay

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (Lowered)
open PlacedAllocation (Ready)
open DynamicPreparationMatch (spine)

theorem leaf_ready (result : ScopedLeafEmission.Result cfg caller position source)
    (valid : Ready env base above caller) (fresh : above < depth) :
    Ready env base above (result.bindings depth) := by
  have covered := (result.allocated (valid.allocated fresh)).covered
  have growth := result.ordered env
  refine ⟨covered, ?_, ?_⟩
  · intro a ha b hb different
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · apply Or.inr
      simpa only [OriginAllocationLedger.move, fresh, ↓reduceIte,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval,
        nexpr_eval] using! valid.room b hb
    · apply Or.inl
      simpa only [OriginAllocationLedger.move, fresh, ↓reduceIte,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval,
        nexpr_eval] using! valid.room a ha
    · exact valid.separated a ha b hb different
  · intro r member
    rcases List.mem_cons.mp member with rfl | member
    · simp only [OriginAllocationLedger.move, fresh, ↓reduceIte,
        Environment.eval, nexpr_eval]
      rfl
    · exact (valid.room r member).trans (Nat.add_le_add_left growth _)

theorem ready (d : Lowered cfg depth before source output)
    (valid : Ready env base above before.position.bindings) (fresh : above < depth) :
    Ready env base above output.after.position.bindings := by
  induction d with
  | nop | conditional | familyConditional => exact valid
  | leaf result plain => exact leaf_ready result valid fresh
  | seq a b ia ib => exact ib (ia valid)

theorem leaf_matched (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position source) (plain : ScopedSequenceRecords.Plain result.op)
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (ready : Ready env offset.logical above before.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ScopedLeafReplay.Conditions cfg env offset above decls result.op) :
    Instrument.IsLeaf source ∧
      DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx source)
        (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
        cursor (ScopedCursorContext.update result offset above env cursor) := by
  have accepted := result.accepted
  cases source with
  | prepMagic species index =>
      exact ⟨trivial, ScopedPreparationReplay.matched result valid positive⟩
  | measP factors destination =>
      refine ⟨trivial, PlacedMeasurementReplay.matched result valid resources ready
        data positive rounds ?_⟩
      obtain ⟨index, operation⟩ := result.surgery_op
      simpa only [operation, ScopedLeafReplay.Conditions] using! conditions
  | meas qubit destination =>
      refine ⟨trivial, PlacedMeasurementReplay.ordinary result valid resources ready
        data positive rounds ?_⟩
      obtain ⟨index, operation⟩ := (ScopedMeasurementReplay.asPauli result).surgery_op
      change result.op = .measure _ _ _ at operation
      simpa only [operation, ScopedLeafReplay.Conditions] using! conditions
  | frameP factors => exact ⟨trivial, ScopedFrameReplay.frame result valid positive⟩
  | ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi =>
      refine ⟨trivial, ScopedRotationReplay.matched result valid positive rounds ?_⟩
      cases operation : result.op <;> try trivial
      simpa only [ScopedLeafReplay.Conditions, operation] using! conditions
  | cond site body => exact False.elim (ScopedLeafReplay.source_leaf result plain)
  | _ => simp [ScopedLeafLowering.leaf] at accepted

noncomputable def replay (d : Lowered cfg depth before source output) (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocation : Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx source cursors
      (spine (d.tree offset above env)) (cursors.map (d.execute offset above env)) := by
  induction d generalizing cursors with
  | nop =>
      change SourceComposition.Derivation _ _ _ _ _ _ _ [] (cursors.map id)
      rw [List.map_id]
      exact .nop
  | leaf result plain =>
      apply SourceComposition.Derivation.leaf (ScopedLeafReplay.source_leaf result plain)
      induction cursors with
      | nil => exact .nil
      | cons c cs ih =>
          exact .cons ((leaf_matched result plain (valid c (by simp))
            (resources c (by simp)) allocation data positive rounds conditions).2)
            (ih (fun c member ↦ valid c (List.mem_cons_of_mem _ member))
              (fun c member ↦ resources c (List.mem_cons_of_mem _ member)))
  | conditional result =>
      apply SourceComposition.Derivation.conditionalFrame
      induction cursors with
      | nil => exact .nil
      | cons c cs ih =>
          exact .cons (ScopedFrameReplay.conditional result (valid c (by simp)) positive)
            (ih (fun c member ↦ valid c (List.mem_cons_of_mem _ member))
              (fun c member ↦ resources c (List.mem_cons_of_mem _ member)))
  | familyConditional scope result =>
      apply SourceComposition.Derivation.conditionalFrame
      induction cursors with
      | nil => exact .nil
      | cons c cs ih =>
          have current := valid c (by simp)
          exact .cons (result.matched offset above env ctx c positive conditions
            current.scope current.family current.data current.records)
            (ih (fun c member ↦ valid c (List.mem_cons_of_mem _ member))
              (fun c member ↦ resources c (List.mem_cons_of_mem _ member)))
  | seq a b ia ib =>
      have middle := ia cursors valid resources allocation conditions.1
      have finalContext := ib (cursors.map (a.execute offset above env))
        (a.contexts cursors valid fresh rounds)
        (fun c member ↦ by
          obtain ⟨initial, original, rfl⟩ := List.mem_map.mp member
          exact ScopedResourceContext.sequence a (resources initial original) above)
        (ready a allocation fresh) conditions.2
      simpa only [ScopedSequenceRecords.Lowered.tree, ScopedSequenceRecords.Lowered.execute,
        List.map_map, Function.comp_def] using!
        TargetContinuation.source_sequence middle finalContext

#verify_clean leaf_ready
#verify_clean ready
#verify_clean leaf_matched
#verify_clean replay

end FormalRV.Compile.PlacedSequenceReplay
