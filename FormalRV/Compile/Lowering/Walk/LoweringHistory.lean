import FormalRV.Compile.Lowering.Walk.ContextHistory
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCorrect

/-!
# Relative write histories of accepted lowering

Accepted lowering constructs relative write histories together with source correspondence. This module defines
a `HistoryReceipt` and its constructors `LocalLowering.lower_history` for local lowering and
`HierarchicalLowering.lower_history` (with `Lowered.history`) for hierarchical lowering. The history witnesses
are conclusions, including for every taken and skipped nested guard, and no callee history or intermediate
compiler context is an input. This strengthens absolute context tracking without changing the existing receipt
API.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

structure HistoryReceipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    extends Receipt cfg env ctx decls gadgets fuel program before result where
  histories : ContextHistory.Branches env state result.after before after

def single_history (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : (do
      let op ← leaf cfg state program
      pure (Result.mk (next cfg state op) [⟨state, op⟩])) = .ok result)
    (conditions : result.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    HistoryReceipt cfg env ctx decls gadgets fuel state program before result := by
  cases ho : leaf cfg state program with
  | error error => simp [ho, Except.bind, Bind.bind] at accepted
  | ok op =>
      have eq : result = ⟨next cfg state op, [⟨state, op⟩]⟩ := by
        simpa [ho, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm
      subst result
      refine ⟨⟨before.map (update cfg env state op),
        leaf_derivation cfg env ctx gadgets fuel state program op positive rounds ho
          (conditions ⟨state, op⟩ (by simp)) before valid, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp hc
        exact (valid original originalMember).next op
      · intro c hc
        obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp hc
        exact ⟨original, originalMember, ContextHistory.step cfg env state original
          (valid original originalMember).bindings.reserved op⟩

noncomputable def lower_history (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    HistoryReceipt cfg env ctx decls gadgets fuel state program before result := by
  induction program generalizing state before result
  case nop =>
    have eq : result = ⟨state, []⟩ := Except.ok.inj accepted.symm
    subst result
    exact ⟨⟨before, .nop, valid⟩, ContextHistory.Branches.refl env state before⟩
  case app first second firstIH secondIH =>
    cases hl : lower cfg state first with
    | error error => simp [lower, hl, Except.bind, Bind.bind] at accepted
    | ok left =>
        cases hr : lower cfg left.after second with
        | error error => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
        | ok right =>
            have eq : result = ⟨right.after, left.items ++ right.items⟩ := by
              simpa [lower, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            have leftConditions : left.Conditions cfg env decls :=
              fun item member ↦ conditions item (List.mem_append_left _ member)
            have rightConditions : right.Conditions cfg env decls :=
              fun item member ↦ conditions item (List.mem_append_right _ member)
            let a := firstIH state before left hl leftConditions valid
            let b := secondIH left.after a.after right hr rightConditions a.invariant
            refine ⟨⟨b.after, ?_, b.invariant⟩, a.histories.trans b.histories⟩
            simpa only [Result.actions, List.map_append] using!
              SourceComposition.Derivation.seq a.derivation b.derivation
  all_goals
    exact single_history cfg env ctx decls gadgets fuel state _ before result positive rounds
      (by simpa only [lower] using! accepted) conditions valid

#verify_clean single_history
#verify_clean lower_history

end FormalRV.Compile.LocalLowering

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open LocalLowering (Config State Invariant)
open GuardedPreparationCursor (Cursor)

structure HistoryReceipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    extends Receipt cfg env ctx decls gadgets fuel program before result where
  histories : ContextHistory.Branches env state result.after before after

noncomputable def Lowered.history (d : Lowered cfg state program result)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.summary.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    HistoryReceipt cfg env ctx decls gadgets fuel state program before result := by
  induction d generalizing ctx before with
  | @«local» cfg state program result accepted =>
      let r := LocalLowering.lower_history cfg env ctx decls gadgets fuel _ _ before _
        positive rounds accepted conditions valid
      refine ⟨⟨r.after, ?_, r.invariant⟩, r.histories⟩
      simpa only [Output.tree, LocalLowering.action_spine] using! r.derivation
  | seq left right firstIH secondIH =>
      have lc : _ := fun item member ↦ conditions item (List.mem_append_left _ member)
      have rc : _ := fun item member ↦ conditions item (List.mem_append_right _ member)
      let a := firstIH (ctx := ctx) (before := before) positive rounds lc valid
      let b := secondIH (ctx := ctx) (before := a.after) positive rounds rc a.invariant
      exact ⟨⟨b.after, TargetContinuation.source_sequence a.sourceProof b.sourceProof,
        b.invariant⟩, a.histories.trans b.histories⟩
  | @guard index band cfg state body result site indexed selected inside insideIH =>
      let r := insideIH (ctx := ctx) (before := before) positive rounds conditions valid
      have safe := inside.safety env
      refine ⟨⟨r.after ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c
        (GuardedExecutionSimulation.reservations (result.output.tree cfg env))), ?_, ?_⟩, ?_⟩
      · change SourceComposition.Derivation _ _ _ _ _ _ _
          [.guard [band.at env] (result.output.tree cfg env)] _
        apply SourceComposition.Derivation.guard r.sourceProof
        intro c member
        rw [(valid c member).index site.idx index indexed]
        exact (valid c member).selector site.reg index band selected
      · intro c member
        rcases List.mem_append.mp member with member | member
        · exact (r.invariant c member).close_taken safe.growth
        · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
          simpa only [Output.reservations] using!
            (valid original originalMember).close_skipped safe.growth safe.windows.ordered
      · intro c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨original, originalMember, history⟩ := r.histories c member
          exact ⟨original, originalMember, ContextHistory.close_taken history⟩
        · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
          exact ⟨original, originalMember, ContextHistory.close_skipped safe.growth original _⟩
  | @embed offset index state body result cfg indexed inside insideIH =>
      let r := insideIH (ctx := ctx.embedded offset) (before := before)
        positive rounds conditions (fun c member ↦ (valid c member).embedded indexed)
      refine ⟨⟨r.after, ?_, ?_⟩, r.histories⟩
      · simpa only [Output.tree_embedded] using!
          (SourceComposition.Derivation.embed (ctx := ctx) (off := offset) r.sourceProof)
      · intro c member
        obtain ⟨original, originalMember, _⟩ := r.histories c member
        exact (r.invariant c member).unembedded
          (valid original originalMember).bindings.scope.placement

/-- No callee history or intermediate compiler context is an input. -/
noncomputable def lower_history (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    HistoryReceipt cfg env ctx decls gadgets fuel state program before result :=
  (derive cfg state program result accepted).history env ctx decls gadgets fuel before
    positive rounds conditions valid

#verify_clean Lowered.history
#verify_clean lower_history

end FormalRV.Compile.HierarchicalLowering
