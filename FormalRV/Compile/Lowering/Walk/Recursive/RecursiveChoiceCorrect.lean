import FormalRV.Compile.Lowering.Walk.Recursive.RecursiveChoiceGrowth
import FormalRV.Compile.Target.SparseReplayBounds

/-!
# Correctness of recursive choice lowering

Accepted recursive choice lowering constructs its histories, join invariants and canonical sparse replay
(`Lowered.correct`, `correct`). The induction follows nested source arms without inlining retained target
loops.
-/

namespace FormalRV.Compile.RecursiveChoice

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open LocalLowering (Config State)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)
open ChoiceSpine (Fresh yesName noName)

theorem Lowered.correct (d : Lowered cfg state serial source result) (env : Environment)
    (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg env decls) (fresh : Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after := by
  induction d generalizing env ctx before with
  | @guard cfg state serial site index band body result indexed selected inside insideIH =>
      obtain ⟨taken, replay, invariants, histories⟩ :=
        insideIH env ctx before positive rounds conditions fresh nonempty valid
      have bound : SparseReplay.ceiling (result.output.tree cfg env) ≤
          env.eval result.after.bindings.next := by
        rw [← SparseReplay.top_spine]
        exact replay.ceiling_bound nonempty (fun c member ↦ (invariants c member).bound)
      let amount := fun c : Cursor ↦ SparseReplay.ceiling (result.output.tree cfg env) - c.reserved
      refine ⟨taken ++ before.map (SparseReplay.advance amount), ?_, ?_, ?_⟩
      · simp only [Output.tree, DynamicPreparationMatch.spine, List.append_nil,
          SourceComposition.expansion, SourceExecution.expandBody]
        rw [SourceComposition.expansion] at replay
        apply SparseReplay.Derivation.guard replay
        intro c member
        rw [(valid c member).exact.index site.idx index indexed]
        exact (valid c member).exact.selector site.reg index band selected
      · intro output member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨input, inputMember, history⟩ := histories output member
          exact ChoiceContext.joined (valid input inputMember) (invariants output member)
            (ContextHistory.close_taken history) (ReservationTraversal.Ordered.refl _)
        · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
          have padded := ChoiceContext.second_entry (valid input inputMember) (inside.ordered env)
          have paddedBound := padded.bound
          have advanced : SparseInvariant cfg env ctx
              (ChoiceContext.secondEntry state result.after)
              (SparseReplay.advance amount input) := by
            refine ⟨?_, padded.exact⟩
            change input.reserved +
              (SparseReplay.ceiling (result.output.tree cfg env) - input.reserved) ≤
                env.eval result.after.bindings.next
            change input.reserved ≤ env.eval result.after.bindings.next at paddedBound
            omega
          exact ChoiceContext.joined (valid input inputMember) advanced
            (ContextHistory.close_skipped (inside.growth env) input (amount input))
            (ReservationTraversal.Ordered.refl _)
      · intro output member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨input, inputMember, history⟩ := histories output member
          exact ⟨input, inputMember, ContextHistory.close_taken history⟩
        · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
          exact ⟨input, inputMember,
            ContextHistory.close_skipped (inside.growth env) input (amount input)⟩
  | @embed cfg state serial offset index body result indexed inside insideIH =>
      obtain ⟨after, replay, invariants, histories⟩ :=
        insideIH env (ctx.embedded offset) before positive rounds
          ((result.output.conditions_embedded cfg env index decls).mpr conditions)
          fresh nonempty (fun c member ↦
            ⟨(valid c member).bound, (valid c member).exact.embedded indexed⟩)
      refine ⟨after, ?_, ?_, histories⟩
      · simpa only [SourceComposition.expansion, SourceExecution.expandBody,
          Output.tree_embedded] using! replay
      · intro output member
        obtain ⟨input, inputMember, history⟩ := histories output member
        exact ⟨(invariants output member).bound,
          (invariants output member).exact.unembedded
            (valid input inputMember).exact.bindings.scope.placement⟩
  | «local» accepted =>
      exact HierarchicalLowering.sparse_history _ env ctx decls gadgets fuel _ _ before _
        positive rounds accepted conditions nonempty valid
  | seq left right firstIH secondIH =>
      obtain ⟨middle, leftReplay, leftValid, leftHistory⟩ :=
        firstIH env ctx before positive rounds conditions.1 fresh nonempty valid
      obtain ⟨after, rightReplay, rightValid, rightHistory⟩ :=
        secondIH env ctx middle positive rounds conditions.2 fresh
          (leftReplay.nonempty nonempty) leftValid
      refine ⟨after, ?_, rightValid, leftHistory.trans rightHistory⟩
      simpa only [Output.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
        SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
  | @choice cfg state serial predicate guard first second a b indexed left right leftIH rightIH =>
      let chosen := ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial)
        (predicate.eval ctx.env ctx.aenv)
      have equivalent : EnvironmentTransport.Equivalent chosen env :=
        ChoiceSyntax.selected_equivalent env (yesName serial) (noName serial) _
          (fresh serial).1 (fresh serial).2
      have chosenValid : ∀ c ∈ before, SparseInvariant cfg chosen ctx state c :=
        fun c member ↦ equivalent.symm.sparse (valid c member)
      have chosenFresh := fresh_transport equivalent.symm fresh
      have leftConditions := a.output.conditions_transport equivalent.symm conditions.1
      have rightConditions := b.output.conditions_transport equivalent.symm conditions.2
      have leftOrder := left.ordered chosen
      have rightOrder := right.ordered chosen
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil before nonempty
      have count := ProductionPredicate.scope_sound
        (valid input member).exact.bindings.scope indexed
      cases selected : predicate.eval ctx.env ctx.aenv with
      | true =>
          obtain ⟨after, replay, invariants, histories⟩ :=
            leftIH chosen ctx before positive rounds leftConditions chosenFresh nonempty chosenValid
          have joined : ContextHistory.Branches chosen state
              (ChoiceContext.join state a.after b.after) before after := by
            intro output member
            obtain ⟨input, inputMember, history⟩ := histories output member
            exact ⟨input, inputMember, ChoiceContext.left_history history b.after⟩
          refine ⟨after, ?_, ?_, equivalent.branches joined⟩
          · rw [selected_spine cfg env serial guard a.output b.output _ count]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody,
              selected, ite_true, chosen] using! replay
          · intro output member
            obtain ⟨input, inputMember, history⟩ := joined output member
            exact equivalent.sparse (ChoiceContext.joined (chosenValid input inputMember)
              (invariants output member) history rightOrder)
      | false =>
          have rightValid : ∀ c ∈ before,
              SparseInvariant cfg chosen ctx (ChoiceContext.secondEntry state a.after) c :=
            fun c member ↦ ChoiceContext.second_entry (chosenValid c member) leftOrder
          obtain ⟨after, replay, invariants, histories⟩ :=
            rightIH chosen ctx before positive rounds rightConditions chosenFresh
              nonempty rightValid
          have joined : ContextHistory.Branches chosen state
              (ChoiceContext.join state a.after b.after) before after := by
            intro output member
            obtain ⟨input, inputMember, history⟩ := histories output member
            exact ⟨input, inputMember, ChoiceContext.right_history
              (ChoiceContext.second_history history) a.after⟩
          refine ⟨after, ?_, ?_, equivalent.branches joined⟩
          · rw [selected_spine cfg env serial guard a.output b.output _ count]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody,
              selected, Bool.false_eq_true, ite_false, chosen] using! replay
          · intro output member
            obtain ⟨input, inputMember, history⟩ := joined output member
            exact equivalent.sparse (ChoiceContext.joined (chosenValid input inputMember)
              (invariants output member) history (ReservationTraversal.Ordered.refl _))

theorem correct (cfg : Config) (state : State) (serial : Nat) (source : QParamPPMAST)
    (result : Result) (accepted : lower cfg state serial source = .ok result)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg env decls) (fresh : Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after :=
  (derive cfg state serial source result accepted).correct env ctx decls gadgets fuel before
    positive rounds conditions fresh nonempty valid

#verify_clean Lowered.correct
#verify_clean correct

end FormalRV.Compile.RecursiveChoice
