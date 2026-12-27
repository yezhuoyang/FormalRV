import FormalRV.Compile.Lowering.Walk.Choice.ChoiceInvariant
import FormalRV.Compile.Lowering.Walk.SparseLoweringHistory

/-!
# Lowering of parameter choices

This module compiles both parameter arms against the same entry bindings and distinct resource bands: `lower`
produces a `Result` and `lowerThen` adds a continuation. Accepted lowering constructs the joined context,
canonical sparse replay and its continuation (`correct`, `correct_then`); neither arm's intermediate histories
nor the joined invariant are theorem inputs. The selected action tree `Result.tree` is the semantic view of
the choice; retained-loop decoding is a separate syntax obligation, not an assumption of the context
construction.
-/

namespace FormalRV.Compile.ChoiceLowering

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GPred)
open TranslationValidation (Environment)
open LocalLowering (Config State bases)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)

structure Result where
  left : HierarchicalLowering.Result
  right : HierarchicalLowering.Result

def Result.after (before : State) (result : Result) : State :=
  ChoiceContext.join before result.left.after result.right.after

def lower (cfg : Config) (before : State) (first second : QParamPPMAST) : Except Unit Result := do
  let left ← HierarchicalLowering.lower cfg before first
  let right ← HierarchicalLowering.lower cfg (ChoiceContext.secondEntry before left.after) second
  return ⟨left, right⟩

theorem inputs (accepted : lower cfg before first second = .ok result) :
    HierarchicalLowering.lower cfg before first = .ok result.left ∧
    HierarchicalLowering.lower cfg (ChoiceContext.secondEntry before result.left.after) second =
      .ok result.right := by
  cases hl : HierarchicalLowering.lower cfg before first with
  | error error => simp [lower, hl, Except.bind, Bind.bind] at accepted
  | ok left =>
      cases hr : HierarchicalLowering.lower cfg (ChoiceContext.secondEntry before left.after)
          second with
      | error error => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
      | ok right =>
          have equal : result = ⟨left, right⟩ := by
            simpa [lower, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
              using! accepted.symm
          subst result
          exact ⟨rfl, hr⟩

def Result.tree (cfg : Config) (env : Environment) (selected : Bool) (result : Result) :
    GuardedTargetExecution.Action :=
  if selected then result.left.output.tree cfg env else result.right.output.tree cfg env

def Result.Conditions (cfg : Config) (env : Environment)
    (decls : List (String × String × Nat)) (result : Result) : Prop :=
  result.left.summary.Conditions cfg env decls ∧ result.right.summary.Conditions cfg env decls

/-- Neither arm's intermediate histories nor the joined invariant are theorem inputs. -/
theorem correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (predicate : GPred) (first second : QParamPPMAST) (before : List Cursor)
    (result : Result) (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state first second = .ok result)
    (conditions : result.Conditions cfg env decls)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx (.ite predicate first second))
      (DynamicPreparationMatch.spine (result.tree cfg env (predicate.eval ctx.env ctx.aenv)))
      after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx (result.after state) c) ∧
      ContextHistory.Branches env state (result.after state) before after := by
  obtain ⟨hl, hr⟩ := inputs accepted
  have leftOrder := (HierarchicalLowering.safety hl env).windows.ordered
  have rightOrder := (HierarchicalLowering.safety hr env).windows.ordered
  cases selected : predicate.eval ctx.env ctx.aenv with
  | true =>
      obtain ⟨after, replay, invariants, histories⟩ :=
        HierarchicalLowering.sparse_history cfg env ctx
        decls gadgets fuel state first before result.left positive rounds hl conditions.1
        nonempty valid
      have joined : ContextHistory.Branches env state (result.after state) before after := by
        intro output member
        obtain ⟨input, inputMember, history⟩ := histories output member
        exact ⟨input, inputMember, ChoiceContext.left_history history result.right.after⟩
      refine ⟨after, ?_, ?_, joined⟩
      · simpa only [Result.tree, selected, ite_true, SourceComposition.expansion,
          SourceExecution.expandBody] using! replay
      · intro output member
        obtain ⟨input, inputMember, history⟩ := joined output member
        exact ChoiceContext.joined (valid input inputMember) (invariants output member)
          history rightOrder
  | false =>
      have rightValid : ∀ c ∈ before,
          SparseInvariant cfg env ctx (ChoiceContext.secondEntry state result.left.after) c :=
        fun c member ↦ ChoiceContext.second_entry (valid c member) leftOrder
      obtain ⟨after, replay, invariants, histories⟩ :=
        HierarchicalLowering.sparse_history cfg env ctx
        decls gadgets fuel (ChoiceContext.secondEntry state result.left.after) second before
        result.right positive rounds hr conditions.2 nonempty rightValid
      have joined : ContextHistory.Branches env state (result.after state) before after := by
        intro output member
        obtain ⟨input, inputMember, history⟩ := histories output member
        exact ⟨input, inputMember, ChoiceContext.right_history
          (ChoiceContext.second_history history) result.left.after⟩
      refine ⟨after, ?_, ?_, joined⟩
      · simpa only [Result.tree, selected, Bool.false_eq_true, ite_false,
          SourceComposition.expansion,
          SourceExecution.expandBody] using! replay
      · intro output member
        obtain ⟨input, inputMember, history⟩ := joined output member
        exact ChoiceContext.joined (valid input inputMember) (invariants output member)
          history (ReservationTraversal.Ordered.refl _)

def lowerThen (cfg : Config) (state : State) (first second tail : QParamPPMAST) :
    Except Unit (Result × HierarchicalLowering.Result) := do
  let choice ← lower cfg state first second
  let ending ← HierarchicalLowering.lower cfg (choice.after state) tail
  return (choice, ending)

theorem then_inputs (accepted : lowerThen cfg state first second tail = .ok output) :
    lower cfg state first second = .ok output.1 ∧
    HierarchicalLowering.lower cfg (output.1.after state) tail = .ok output.2 := by
  cases hc : lower cfg state first second with
  | error error => simp [lowerThen, hc, Except.bind, Bind.bind] at accepted
  | ok choice =>
      cases ht : HierarchicalLowering.lower cfg (choice.after state) tail with
      | error error => simp [lowerThen, hc, ht, Except.bind, Bind.bind] at accepted
      | ok ending =>
          have equal : output = (choice, ending) := by
            simpa [lowerThen, hc, ht, Except.bind, Bind.bind, Except.pure, Pure.pure]
              using! accepted.symm
          subst output
          exact ⟨rfl, ht⟩

theorem correct_then (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (predicate : GPred) (first second tail : QParamPPMAST) (before : List Cursor)
    (output : Result × HierarchicalLowering.Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lowerThen cfg state first second tail = .ok output)
    (conditions : output.1.Conditions cfg env decls)
    (tailConditions : output.2.summary.Conditions cfg env decls)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx (.app (.ite predicate first second) tail))
      (DynamicPreparationMatch.spine (TargetContinuation.attach
        (output.1.tree cfg env (predicate.eval ctx.env ctx.aenv))
        (output.2.output.tree cfg env)))
      after ∧ (∀ c ∈ after, SparseInvariant cfg env ctx output.2.after c) ∧
      ContextHistory.Branches env state output.2.after before after := by
  obtain ⟨hc, ht⟩ := then_inputs accepted
  obtain ⟨middle, choiceReplay, choiceValid, choiceHistory⟩ := correct cfg env ctx decls gadgets
    fuel state predicate first second before output.1 positive rounds hc conditions nonempty valid
  obtain ⟨after, tailReplay, tailValid, tailHistory⟩ :=
    HierarchicalLowering.sparse_history cfg env ctx
    decls gadgets fuel (output.1.after state) tail middle output.2 positive rounds ht
    tailConditions (choiceReplay.nonempty nonempty) choiceValid
  refine ⟨after, ?_, tailValid, choiceHistory.trans tailHistory⟩
  simpa only [SourceComposition.expansion, SourceExecution.expandBody,
    TargetContinuation.spine_attach] using! SparseReplay.Derivation.seq choiceReplay tailReplay

#verify_clean inputs
#verify_clean correct
#verify_clean then_inputs
#verify_clean correct_then

end FormalRV.Compile.ChoiceLowering
