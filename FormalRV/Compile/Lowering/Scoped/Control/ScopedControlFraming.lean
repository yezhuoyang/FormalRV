import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceFraming

/-!
# Framed decoding of sequences, embeddings and runtime guards

This module constructs framed decoding for compiler-generated sequences, embeddings and runtime guards:
`check` is the executable admission, and `accepted` shows that an accepted derivation yields a `Certificate`
built by `construct`, with `related_ceiling` and `ceiling` bounding the replay. The proof preserves both
active branch behavior and the reservation of an untaken branch.
-/

namespace FormalRV.Compile.ScopedControlFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open ScopedControlLowering (Lowered)
open CallAtomicCorrespondence (context)
open DynamicPreparationMatch (spine)

variable {code : CodeBlock}

theorem related_ceiling (related : TargetReplayTransport.Relates code decls a b) :
    SparseReplay.ceiling a = SparseReplay.ceiling b := by
  cases related with
  | @atom a b same =>
      cases a <;> cases b <;>
        simp_all [TargetReplayTransport.AtomCompatible, SparseReplay.ceiling]
  | guard inside reserved => exact reserved

theorem ceiling (related : List.Forall₂ (TargetReplayTransport.Relates code decls)
    (spine a) (spine b)) : SparseReplay.ceiling a = SparseReplay.ceiling b := by
  have top {left right} (same : List.Forall₂ (TargetReplayTransport.Relates code decls)
      left right) : SparseReplay.top left = SparseReplay.top right := by
    induction same with
    | nil => rfl
    | cons head tail ih => simp only [SparseReplay.top, related_ceiling head, ih]
  simpa only [SparseReplay.top_spine] using! top related

def check (above : Nat) (d : Lowered cfg depth before source output) : Bool :=
  match d with
  | .sequence body => ScopedSequenceFraming.check above body
  | .embed _ body => check above body
  | .seq a b => check above a && check above b
  | @Lowered.guard _ _ _ _ _ pair _ _ _ _ body =>
      decide (above < pair.2) && check above body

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
  | sequence body =>
      let c := ScopedSequenceFraming.construct body accepted names offset env gadgets fuel decls
      exact ⟨c.tree, c.decoding, c.compatible⟩
  | embed indexed body ih =>
      let c := ih accepted names
      exact ⟨c.tree, c.decoding, c.compatible⟩
  | seq a b ia ib =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp accepted
      let ca := ia left names
      let cb := ib right names
      refine ⟨TargetContinuation.attach ca.tree cb.tree,
        TargetContinuation.append ca.decoding cb.decoding, ?_⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach] using!
        List.rel_append ca.compatible cb.compatible
  | @guard cfg depth before site index pair source output indexed selected body ih =>
      obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp accepted
      have localPair : above < pair.2 := of_decide_eq_true fresh
      let c := ih checked names
      refine ⟨.seq (.guard [((ScopedRecordOrigins.movePair offset.record above pair).1.at env)]
        c.tree) .skip, .guard ?_ ?_ .nil, .cons (.guard c.compatible (ceiling c.compatible)) .nil⟩
      · simp [TargetExecution.Context.selector, context, CallLocalOperands.frame,
          ValidationTraversal.offsetBand, ScopedRecordOrigins.movePair, localPair,
          ProgramRelocation.band, Band.at, Environment.eval, nexpr_eval]
      · rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized c.decoding]
        exact TargetContinuation.budget c.decoding 1

theorem accepted (d : Lowered cfg depth before source output) (checked : check above d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) :
    (TargetDerivationProducer.certify gadgets d.budget fuel (context env offset)
      output.instructions).isSome = true :=
  TargetDerivationComplete.accepted
    (construct d checked names offset env gadgets fuel decls).decoding

#verify_clean related_ceiling
#verify_clean ceiling
#verify_clean construct
#verify_clean accepted

end FormalRV.Compile.ScopedControlFraming
