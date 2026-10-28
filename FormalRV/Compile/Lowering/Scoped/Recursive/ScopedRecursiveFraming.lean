import FormalRV.Compile.Lowering.Scoped.Call.CallRangeFraming
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveSyntax

/-!
# Framed decoding of recursive scoped lowering

Framing follows the actual recursive compiler receipt, including parameter choices and record-family guards.
The finite `check` requires that choice-loop binders leave the captured resource bases unchanged;
`Certificate` is the framing evidence and `construct` builds it from an accepted lowering.
-/

namespace FormalRV.Compile.ScopedRecursiveFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open ScopedRecursiveLowering (Lowered)
open CallAtomicCorrespondence (context)
open DynamicPreparationMatch (spine)

def check (offset : ProgramRelocation.Offsets) (above : Nat)
    (d : Lowered cfg depth serial before source output) : Bool :=
  match d with
  | .basic body => ScopedControlFraming.check above body
  | .embed _ body => check offset above body
  | .seq a b => check offset above a && check offset above b
  | @Lowered.guard _ _ _ _ _ _ pair _ _ _ _ body =>
      decide (above < pair.2) && check offset above body
  | @Lowered.familyGuard _ _ _ _ _ _ _ pair _ _ _ _ body =>
      decide (above < pair.2) && check offset above body
  | @Lowered.choice _ _ serial _ _ _ _ _ _ _ _ left right =>
      ScopedLoopExitState.offsetFree (ChoiceSpine.yesName serial) offset &&
        ScopedLoopExitState.offsetFree (ChoiceSpine.noName serial) offset &&
        check offset above left && check offset above right

abbrev Certificate (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) :=
  CallRangeFraming.Certificate cfg.code decls gadgets d.budget fuel env offset
    output.instructions (d.tree offset above env)

noncomputable def construct (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (accepted : check offset above d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (gadgets : List Gadget) (fuel : Nat)
    (decls : List (String × String × Nat)) :
    Certificate d offset above env gadgets fuel decls := by
  induction d generalizing env with
  | basic body =>
      let c := ScopedControlFraming.construct body accepted names offset env gadgets fuel decls
      exact ⟨c.tree, c.decoding, c.compatible⟩
  | embed indexed body ih => exact ih accepted names env
  | seq a b ia ib =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp accepted
      let ca := ia left names env
      let cb := ib right names env
      refine ⟨TargetContinuation.attach ca.tree cb.tree,
        TargetContinuation.append ca.decoding cb.decoding, ?_⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach] using
        List.rel_append ca.compatible cb.compatible
  | @guard cfg depth serial before site index pair source output indexed selected body ih
    | @familyGuard scope cfg depth serial before site index pair source output
        indexed selected body ih =>
      obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp accepted
      have localPair : above < pair.2 := of_decide_eq_true fresh
      let c := ih checked names env
      refine ⟨.seq (.guard [((ScopedRecordOrigins.movePair offset.record above pair).1.at env)]
        c.tree) .skip, .guard ?_ ?_ .nil,
        .cons (.guard c.compatible (ScopedControlFraming.ceiling c.compatible)) .nil⟩
      · simp [TargetExecution.Context.selector, context, CallLocalOperands.frame,
          ValidationTraversal.offsetBand, ScopedRecordOrigins.movePair, localPair,
          ProgramRelocation.band, Band.at, Environment.eval, nexpr_eval]
      · rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized c.decoding]
        exact TargetContinuation.budget c.decoding 1
  | @choice cfg depth serial before predicate index first second a b indexed left right ia ib =>
      have checked :
          ((ScopedLoopExitState.offsetFree (ChoiceSpine.yesName serial) offset = true ∧
            ScopedLoopExitState.offsetFree (ChoiceSpine.noName serial) offset = true) ∧
            check offset above left = true) ∧ check offset above right = true := by
        simpa only [check, Bool.and_eq_true] using accepted
      let ca := CallRangeFraming.construct cfg.code decls gadgets left.budget fuel env offset
        a.instructions (left.tree offset above) (ChoiceSpine.yesName serial) (.lit 0) index
        checked.1.1.1 (fun e ↦ ia checked.1.2 names e)
      let cb := CallRangeFraming.construct cfg.code decls gadgets right.budget fuel env offset
        b.instructions (right.tree offset above) (ChoiceSpine.noName serial) (.lit 0)
        (.sub (.lit 1) index) checked.1.1.2 (fun e ↦ ib checked.2 names e)
      refine ⟨TargetContinuation.attach ca.tree cb.tree,
        TargetContinuation.append ca.decoding cb.decoding, ?_⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach, CallRangeFraming.tree,
        ScopedRecursiveLowering.loopTree, Environment.eval, nexpr_eval,
        Nat.sub_zero, Nat.zero_add] using List.rel_append ca.compatible cb.compatible

#verify_clean construct

end FormalRV.Compile.ScopedRecursiveFraming
