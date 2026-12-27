import FormalRV.Compile.Lowering.Scoped.Leaf.ScopedLeafFraming
import FormalRV.Compile.Target.TargetDerivationComplete

/-!
# Framed decoding of scoped sequence lowering

This module proves framed decoding of the scoped sequence compiler's generated instructions. The finite
`check` requires local logical operands and local conditional selectors; all semantic receipts follow:
`construct` builds the `Certificate` and `accepted` states the result for a checked lowering.
-/

namespace FormalRV.Compile.ScopedSequenceFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open ScopedSequenceRecords (Lowered)
open CallAtomicCorrespondence (context)
open DynamicPreparationMatch (spine)

def check (above : Nat) (d : Lowered cfg depth before source output) : Bool :=
  match d with
  | .nop _ => true
  | .leaf result _ => decide (ScopedLeafFraming.Local above result.op)
  | .conditional result =>
      CallLocalOperands.check above result.target && decide (above < result.pair.2)
  | .familyConditional _ result =>
      CallLocalOperands.check above result.target && decide (above < result.pair.2)
  | .seq a b => check above a && check above b

structure Certificate (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) where
  tree : GuardedTargetExecution.Action
  decoding : TargetComposition.Derivation gadgets d.budget fuel (context env offset)
    output.instructions tree
  compatible : List.Forall₂ (TargetReplayTransport.Relates cfg.code decls)
    (spine (d.tree offset above env)) (spine tree)

noncomputable def construct (d : Lowered cfg depth before source output)
    (accepted : check above d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) :
    Certificate d offset above env gadgets fuel decls := by
  induction d with
  | nop before => exact ⟨.skip, .nil, .nil⟩
  | @leaf before source result plain =>
      have held : ScopedLeafFraming.Local above result.op := of_decide_eq_true accepted
      let position := ScopedRecursiveContext.entry before.position.bindings
        before.position.position
      let c := ScopedLeafFraming.construct cfg position result.op plain held
        (names position.serial) offset env gadgets fuel decls
      exact ⟨_, c.decoding, .cons (.atom c.compatible) .nil⟩
  | conditional result =>
      obtain ⟨held, fresh⟩ := Bool.and_eq_true_iff.mp accepted
      have operands := CallLocalOperands.check_iff.mp held
      have selected : above < result.pair.2 := of_decide_eq_true fresh
      refine ⟨.seq (.atom ((result.move offset above).action env)) .skip,
        .primitive (.conditional _ _) ?_ .nil,
        .cons (.atom (TargetReplayEquivalence.atom_refl _)) .nil⟩
      unfold ScopedConditional.Result.instruction
      rw [← CallAtomicCorrespondence.conditional env offset above result.target
        (.bits .cRec result.pair.1 result.pair.2) operands (by
          intro reg band depth equal
          cases equal
          exact selected)]
      exact (result.move offset above).atomic env
  | familyConditional scope result =>
      obtain ⟨held, fresh⟩ := Bool.and_eq_true_iff.mp accepted
      have operands := CallLocalOperands.check_iff.mp held
      have selected : above < result.pair.2 := of_decide_eq_true fresh
      refine ⟨.seq (.atom (result.action offset above env)) .skip,
        .primitive (.conditional _ _) ?_ .nil,
        .cons (.atom (TargetReplayEquivalence.atom_refl _)) .nil⟩
      unfold ScopedFamilyConditional.Result.instruction
      rw [← CallAtomicCorrespondence.conditional env offset above result.target
        (.bits .cRec result.pair.1 result.pair.2) operands (by
          intro reg band depth equal
          cases equal
          exact selected)]
      exact result.atomic offset above env
  | seq a b ia ib =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp accepted
      let ca := ia left
      let cb := ib right
      refine ⟨TargetContinuation.attach ca.tree cb.tree,
        TargetContinuation.append ca.decoding cb.decoding, ?_⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach] using!
        List.rel_append ca.compatible cb.compatible

theorem accepted (d : Lowered cfg depth before source output) (checked : check above d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) :
    (TargetDerivationProducer.certify gadgets d.budget fuel (context env offset)
      output.instructions).isSome = true :=
  TargetDerivationComplete.accepted
    (construct d checked names offset env gadgets fuel decls).decoding

#verify_clean construct
#verify_clean accepted

end FormalRV.Compile.ScopedSequenceFraming
