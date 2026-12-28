import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLowering
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramPorts

/-!
# Active-port histories of the recursive record dispatcher

This module proves exact active-port histories for the recursive record dispatcher (`of_replay`):
its canonical replay fixes the output cursors (`same_outputs`), and the port histories are proved
against those same executed branches.
-/

namespace FormalRV.Compile.RecordContextPorts

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering
open RecursiveRecordSummary (Tracks)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem same_outputs
    (first : SparseReplay.Derivation code decls inputs source
      (DynamicPreparationMatch.spine tree) after)
    (second : SparseReplay.Derivation code decls inputs source
      (DynamicPreparationMatch.spine tree) other) (nonempty : inputs ≠ []) : after = other :=
  Option.some.inj ((ScopedSparseReplay.producer_after first nonempty).symm.trans
    (ScopedSparseReplay.producer_after second nonempty))

theorem of_replay
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat)
    (replay : SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after) :
    ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
      output.after.core.position.bindings.ports inputs after := by
  induction d generalizing env ctx inputs after with
  | block body =>
      exact ScopedProgramPorts.of_replay body env ctx inputs nonempty valid floors ready fresh
        data positive rounds held names fuel replay
  | embed indexed body ih =>
      apply ih env (ctx.embedded _) inputs nonempty
        (fun c member ↦ ⟨(valid c member).bound,
          ScopedEmbeddingContext.enter (valid c member).exact indexed⟩)
        (fun c member ↦ ScopedEmbeddingContext.resources_enter (floors c member) _)
        tracked ready fresh data positive rounds held names
      simpa only [Lowered.tree, SourceComposition.expansion, SourceExecution.expandBody]
        using! replay
  | conditional result =>
      have same : after = inputs := same_outputs replay
        (by simpa only [Lowered.tree, DynamicPreparationMatch.spine, List.append_nil] using!
          result.replay inputs valid positive held tracked)
        nonempty
      subst after
      exact fun c member ↦ ⟨c, member, rfl, ScopedPortHistory.refl _ _ _ _ _ _⟩
  | seq left right ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftTracked⟩ :=
        left.correct_context env ctx inputs nonempty valid floors tracked ready fresh data positive
          rounds held names fuel
      have leftPorts := ia env ctx inputs nonempty valid floors tracked ready fresh data positive
        rounds held names leftReplay
      have middleNonempty := leftReplay.nonempty nonempty
      have middleReady := left.ready env ready fresh
      obtain ⟨final, rightReplay, rightValid, rightFloors, rightTracked⟩ :=
        right.correct_context env ctx middle middleNonempty leftValid leftFloors leftTracked
          middleReady fresh data positive rounds held names fuel
      have rightPorts := ib env ctx middle middleNonempty leftValid leftFloors leftTracked
        middleReady fresh data positive rounds held names rightReplay
      have same : after = final := same_outputs replay (by
        simpa only [Lowered.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
          SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay)
        nonempty
      exact same.symm ▸ leftPorts.trans rightPorts
  | @guard cfg scope offset above depth gadgets decls serial before site source output
      result body ih =>
      obtain ⟨taken, inside, validAfter, floorsAfter, trackedAfter⟩ :=
        body.correct_context env ctx inputs nonempty valid floors tracked ready fresh data positive
          rounds held names fuel
      have ports := ih env ctx inputs nonempty valid floors tracked ready fresh data positive rounds
        held names inside
      let amount := fun c : Cursor ↦ SparseReplay.ceiling (body.tree env) - c.reserved
      have same : after = taken ++ inputs.map (SparseReplay.advance amount) :=
        same_outputs replay (by
          simp only [Lowered.tree, DynamicPreparationMatch.spine, List.append_nil,
            SourceComposition.expansion, SourceExecution.expandBody]
          rw [SourceComposition.expansion] at inside
          exact SparseReplay.Derivation.guard inside
            (fun c member ↦ result.lookup (valid c member) held (tracked c member))) nonempty
      subst after
      intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨initial, present, family, delta⟩ := ports c member
        exact ⟨initial, present, family, ScopedPortHistory.taken delta⟩
      · obtain ⟨initial, present, rfl⟩ := List.mem_map.mp member
        exact ⟨initial, present, rfl, ScopedPortHistory.skipped env offset.logical above
          initial.family before.core output.after.core initial.addressing.ancilla⟩
  | @choice cfg scope offset above depth gadgets decls serial before predicate index first second
      a b indexed left right ia ib =>
      let chosen := ChoiceSyntax.selectedEnvironment env (ChoiceSpine.yesName serial)
        (ChoiceSpine.noName serial) (predicate.eval ctx.env ctx.aenv)
      have equivalent : EnvironmentTransport.Equivalent chosen env :=
        ChoiceSyntax.selected_equivalent env _ _ _ (names serial).1 (names serial).2
      have chosenValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above chosen
          ctx before.core c := fun c member ↦ equivalent.symm.scoped_sparse (valid c member)
      have chosenFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg chosen offset
          before.core c := fun c member ↦ equivalent.symm.scoped_resources (floors c member)
      have chosenTracked : ∀ c ∈ inputs, Tracks chosen before.records c.records :=
        fun c member ↦ RecursiveContextTransport.tracks equivalent.symm (tracked c member)
      have chosenHeld : SymbolicSelectorRange.Holds chosen scope := by
        intro bound member
        simpa only [equivalent.eval] using! held bound member
      have chosenNames := RecursiveChoice.fresh_transport equivalent.symm names
      have chosenReady := PlacedRecursiveAllocation.transport equivalent.symm ready
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
      have count := ProductionPredicate.scope_sound (valid input member).exact.scope indexed
      have selectedSpine := RecordChoiceSyntax.selected_spine env serial index left.tree
        right.tree _ count
      cases selected : predicate.eval ctx.env ctx.aenv with
      | true =>
          obtain ⟨final, canonical, _, _, _⟩ := left.correct_context chosen ctx inputs nonempty
            chosenValid chosenFloors chosenTracked chosenReady fresh data positive rounds chosenHeld
            chosenNames fuel
          have ports := ia chosen ctx inputs nonempty chosenValid chosenFloors chosenTracked
            chosenReady fresh data positive rounds chosenHeld chosenNames canonical
          have same : after = final := same_outputs replay (by
            simp only [Lowered.tree]
            rw [selectedSpine]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              ite_true, chosen] using! canonical) nonempty
          subst after
          intro c member
          obtain ⟨initial, present, family, delta⟩ := ports c member
          exact ⟨initial, present, family, ScopedPortHistory.transport equivalent
            (ScopedPortHistory.choice_left delta b.after.core)⟩
      | false =>
          have growth := left.ordered chosen
          have entryValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above chosen
              ctx (secondEntry before a.after).core c := fun c member ↦
            ScopedChoiceContext.second_entry (chosenValid c member) growth.2.2.2
          have entryFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg chosen offset
              (secondEntry before a.after).core c := fun c member ↦
            ScopedChoiceContext.resources_advance (chosenFloors c member) growth
          obtain ⟨_, shape⟩ := left.ports
          have entryReady := PlacedRecursiveAllocation.second_ready
            (left.ready chosen chosenReady fresh) shape fresh
          obtain ⟨final, canonical, _, _, _⟩ := right.correct_context chosen ctx inputs nonempty
            entryValid entryFloors chosenTracked entryReady fresh data positive rounds chosenHeld
            chosenNames fuel
          have ports := ib chosen ctx inputs nonempty entryValid entryFloors chosenTracked
            entryReady
            fresh data positive rounds chosenHeld chosenNames canonical
          have same : after = final := same_outputs replay (by
            simp only [Lowered.tree]
            rw [selectedSpine]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              Bool.false_eq_true, ite_false, chosen] using! canonical) nonempty
          subst after
          intro c member
          obtain ⟨initial, present, family, delta⟩ := ports c member
          exact ⟨initial, present, family, ScopedPortHistory.transport equivalent
            (ScopedPortHistory.choice_right delta a.after.core)⟩

#verify_clean same_outputs
#verify_clean of_replay

end FormalRV.Compile.RecordContextPorts
