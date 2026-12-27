import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveSyntax
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseGuard
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedControlHistories
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedRecursiveAllocation

/-!
# Recursive replay with exact record and port histories

One recursive induction, `correct_histories`, derives canonical replay, returned invariants, and exact record
and active-port histories for the scope-aware recursive lowering. Both histories fix their incoming maps and
retain producer origins; unused reservations never become fictitious writes. `histories_of_replay` gives the
same histories for any replay of the emitted spine, and `certifies_histories` packages the result.
-/

namespace FormalRV.Compile.PlacedRecursiveHistory

open ScopedRecursiveLowering
open ScopedRecursiveLowering.Lowered (tree)
open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant boundary)
open ChoiceSpine (Fresh yesName noName)

theorem correct_histories (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors after ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports cursors after := by
  induction d generalizing env ctx cursors with
  | basic body =>
      exact PlacedControlHistories.correct_histories body cursors nonempty valid floors ready
        fresh data positive rounds conditions
  | embed indexed body ih =>
      obtain ⟨after, replay, validAfter, floorsAfter, histories, portHistories⟩ :=
        ih env (ctx.embedded _) cursors nonempty
        (fun c member ↦ ⟨(valid c member).bound,
          ScopedEmbeddingContext.enter (valid c member).exact indexed⟩)
        (fun c member ↦ ScopedEmbeddingContext.resources_enter (floors c member) _)
        ready fresh data positive rounds conditions names
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil cursors nonempty
      refine ⟨after, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [SourceComposition.expansion, SourceExecution.expandBody] using! replay
      · intro c member
        exact ⟨(validAfter c member).bound, ScopedEmbeddingContext.leave (validAfter c member).exact
          (valid input ‹input ∈ cursors›).exact.scope.placement⟩
      · intro c member
        exact ScopedEmbeddingContext.resources_leave (floorsAfter c member)
      · exact histories
      · exact portHistories
  | seq a b ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftHistory, leftPortHistory⟩ :=
        ia env ctx cursors nonempty valid floors
        ready fresh data positive rounds conditions.1 names
      obtain ⟨after, rightReplay, rightValid, rightFloors, rightHistory, rightPortHistory⟩ := ib
        env ctx middle
        (leftReplay.nonempty nonempty) leftValid leftFloors
        (PlacedRecursiveAllocation.ready a ready fresh) fresh data positive rounds
        conditions.2 names
      refine ⟨after, ?_, rightValid, rightFloors, leftHistory.trans rightHistory,
        leftPortHistory.trans rightPortHistory⟩
      simpa only [tree, TargetContinuation.spine_attach, SourceComposition.expansion,
        SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
  | @guard _ _ _ _ _ _ _ _ output indexed selected body ih
  | @familyGuard _ _ _ _ _ _ _ _ _ output indexed selected body ih =>
      have bodyConditions : body.Conditions env offset above decls := by
        first | exact conditions | exact conditions.2
      obtain ⟨taken, replay, validAfter, floorsAfter, histories, portHistories⟩ :=
        ih env ctx cursors nonempty valid floors
        ready fresh data positive rounds bodyConditions names
      have bound : SparseReplay.ceiling (body.tree offset above env) ≤
          boundary env offset output.after := by
        rw [← SparseReplay.top_spine]
        exact replay.ceiling_bound nonempty (fun c member ↦ (validAfter c member).bound)
      let amount := fun c : Cursor ↦ SparseReplay.ceiling (body.tree offset above env) - c.reserved
      have growth := body.ordered env offset
      obtain ⟨_, portShape⟩ := body.ports
      obtain ⟨_, recordShape⟩ := body.records
      refine ⟨taken ++ cursors.map (SparseReplay.advance amount), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [tree, DynamicPreparationMatch.spine, List.append_nil,
          SourceComposition.expansion, SourceExecution.expandBody]
        rw [SourceComposition.expansion] at replay
        apply SparseReplay.Derivation.guard replay
        intro c member
        rw [(valid c member).exact.scope.index _ _ _ _ _ _ _ indexed]
        first
        | exact ScopedRecordContext.selected _ _ _ _ _ (valid c member).exact.records _ _ _ selected
        | exact selected.placed_lookup env conditions.1 offset.record above c.records
            (valid c member).exact.records
      · intro c member
        rcases List.mem_append.mp member with member | member
        · exact ScopedSparseGuard.taken (validAfter c member) portShape recordShape
        · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
          apply ScopedSparseGuard.skipped (valid input inputMember) _ growth.2.2.2
          have old : input.reserved ≤ boundary env offset output.after :=
            (valid input inputMember).bound.trans growth.2.2.2
          dsimp [amount]
          omega
      · intro c member
        rcases List.mem_append.mp member with member | member
        · have active := floorsAfter c member
          exact ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
            active.syndromeFloor, active.names⟩
        · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
          have widened := ScopedChoiceContext.resources_advance (floors input inputMember) growth
          exact ⟨widened.recordCeiling, widened.physicalFloor, widened.recordFloor,
            widened.syndromeFloor, widened.names⟩
      · intro c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨initial, initialMember, inside⟩ := histories c member
          exact ⟨initial, initialMember, ScopedRecordHistory.taken inside⟩
        · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
          exact ⟨initial, initialMember,
            ScopedRecordHistory.skipped env offset.record above _ _ initial.records⟩
      · intro c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨initial, initialMember, inside⟩ := portHistories c member
          exact ⟨initial, initialMember, inside.1, ScopedPortHistory.taken inside.2⟩
        · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
          exact ⟨initial, initialMember, rfl,
            ScopedPortHistory.skipped env offset.logical above initial.family _ _ _⟩
  | @choice cfg depth serial before predicate index first second a b indexed left right ia ib =>
      let chosen := ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial)
        (predicate.eval ctx.env ctx.aenv)
      have equivalent : EnvironmentTransport.Equivalent chosen env :=
        ChoiceSyntax.selected_equivalent env (yesName serial) (noName serial) _
          (names serial).1 (names serial).2
      have chosenNames := RecursiveChoice.fresh_transport equivalent.symm names
      have chosenValid : ∀ c ∈ cursors, Invariant cfg offset above chosen ctx before c :=
        fun c member ↦ equivalent.symm.scoped_sparse (valid c member)
      have chosenFloors : ∀ c ∈ cursors,
          ScopedResourceContext.Invariant cfg chosen offset before c :=
        fun c member ↦ equivalent.symm.scoped_resources (floors c member)
      have chosenReady := PlacedRecursiveAllocation.transport equivalent.symm ready
      have leftConditions := (left.conditions_transport equivalent).mpr conditions.1
      have rightConditions := (right.conditions_transport equivalent).mpr conditions.2
      have leftOrder := left.ordered chosen offset
      have rightOrder := right.ordered chosen offset
      obtain ⟨_, leftPorts⟩ := left.ports
      obtain ⟨_, leftRecords⟩ := left.records
      obtain ⟨_, rightPorts⟩ := right.ports
      obtain ⟨_, rightRecords⟩ := right.records
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil cursors nonempty
      have count := ProductionPredicate.scope_sound (valid input member).exact.scope indexed
      cases selected : predicate.eval ctx.env ctx.aenv with
      | true =>
          obtain ⟨after, replay, validAfter, floorsAfter, histories, portHistories⟩ :=
            ia chosen ctx cursors nonempty
            chosenValid chosenFloors chosenReady fresh data positive rounds
            leftConditions chosenNames
          refine ⟨after, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [tree]
            rw [selected_spine env serial index _ _ _ count]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              ite_true, chosen] using! replay
          · intro c member
            exact equivalent.scoped_sparse (ScopedChoiceContext.left_return
              (validAfter c member) leftPorts leftRecords rightOrder.2.2.2)
          · intro c member
            exact equivalent.scoped_resources
              (ScopedChoiceContext.resources_advance (floorsAfter c member) rightOrder)
          · intro c member
            obtain ⟨initial, initialMember, inside⟩ := histories c member
            exact ⟨initial, initialMember, ScopedRecordHistory.transport equivalent
              (ScopedRecordHistory.choice_left inside _)⟩
          · intro c member
            obtain ⟨initial, initialMember, inside⟩ := portHistories c member
            exact ⟨initial, initialMember, inside.1, ScopedPortHistory.transport equivalent
              (ScopedPortHistory.choice_left inside.2 _)⟩
      | false =>
          have entry : ∀ c ∈ cursors, Invariant cfg offset above chosen ctx
              (ScopedChoiceContext.secondEntry before a.after) c :=
            fun c member ↦ ScopedChoiceContext.second_entry (chosenValid c member) leftOrder.2.2.2
          have entryFloors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg chosen offset
              (ScopedChoiceContext.secondEntry before a.after) c :=
            fun c member ↦ ScopedChoiceContext.resources_advance (chosenFloors c member) leftOrder
          obtain ⟨after, replay, validAfter, floorsAfter, histories, portHistories⟩ :=
            ib chosen ctx cursors nonempty entry
            entryFloors (PlacedRecursiveAllocation.second_ready
              (PlacedRecursiveAllocation.ready left chosenReady fresh) leftPorts fresh)
            fresh data positive rounds rightConditions chosenNames
          refine ⟨after, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [tree]
            rw [selected_spine env serial index _ _ _ count]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              Bool.false_eq_true, ite_false, chosen] using! replay
          · intro c member
            exact equivalent.scoped_sparse
              (ScopedChoiceContext.right_return (validAfter c member) rightPorts rightRecords)
          · intro c member
            have active := floorsAfter c member
            apply equivalent.scoped_resources
            exact ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
              active.syndromeFloor, active.names⟩

          · intro c member
            obtain ⟨initial, initialMember, inside⟩ := histories c member
            exact ⟨initial, initialMember, ScopedRecordHistory.transport equivalent
              (ScopedRecordHistory.choice_right inside _)⟩
          · intro c member
            obtain ⟨initial, initialMember, inside⟩ := portHistories c member
            exact ⟨initial, initialMember, inside.1, ScopedPortHistory.transport equivalent
              (ScopedPortHistory.choice_right inside.2 _)⟩


theorem histories_of_replay (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env)
    (replay : SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after) :
    ScopedRecordHistory.Branches env offset.record above before.records.exports
      output.after.records.exports cursors after ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports cursors after := by
  obtain ⟨generated, canonical, _, _, records, ports⟩ := correct_histories d env ctx cursors
    nonempty
    valid floors ready fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  have same : after = generated := Option.some.inj
    ((ScopedSparseReplay.producer_after replay nonempty).symm.trans
      (ScopedSparseReplay.producer_after canonical nonempty))
  exact same.symm ▸ And.intro records ports

theorem certifies_histories (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls cursors
        (SourceExecution.expand gadgets fuel ctx source) (d.tree offset above env) =
          some certificate ∧
      (∀ c ∈ certificate.after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors certificate.after ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports cursors certificate.after ∧
      (∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env)
          (output.instructions.map (ProgramRelocation.program offset above)) =
            .ok (d.tree offset above env)) := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ := correct_histories d env ctx
    cursors
    nonempty valid floors ready fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, ending.symm ▸ validAfter, ending.symm ▸ floorsAfter,
    ending.symm ▸ histories, ending.symm ▸ ports, fun targetGadgets budget targetFuel enough ↦
      d.expands offset above env targetGadgets budget targetFuel enough⟩

#verify_clean correct_histories
#verify_clean histories_of_replay
#verify_clean certifies_histories

end FormalRV.Compile.PlacedRecursiveHistory
