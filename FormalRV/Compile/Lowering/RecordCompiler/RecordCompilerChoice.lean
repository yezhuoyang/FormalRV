import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerControl

/-!
# Parameter-choice composition for recursive receipts

This module composes parameter choices for recursive receipts: `certificate` builds the receipt of a choice
and `output` its returned state. Both arms reserve storage, the selected arm supplies the actual histories,
and only the redundant flat record cache is erased.
-/

namespace FormalRV.Compile.RecordCompilerChoice

open FormalRV.QParamPPM
open RecordContextLowering (State Output secondEntry)
open RecordCompilerCertificate (Receipt)
open RecordCompilerControl (erase erase_valid)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecursiveRecordSummary (Tracks)

def output (before : State) (serial : Nat) (guard : FormalRV.QEC.Parametric.IdxExpr)
    (left right : Output) : Output :=
  ⟨⟨ScopedChoiceContext.join (erase before.core) (erase left.after.core) (erase right.after.core),
    RecursiveRecordChoice.join before.records left.after.records right.after.records⟩,
    RecordChoiceSyntax.instructions serial guard left.instructions right.instructions,
    right.nextName⟩

def certificate (indexed : ProductionPredicate.lower predicate = some index)
    (left : Receipt cfg scope offset above depth gadgets decls (serial + 1) before first a)
    (right : Receipt cfg scope offset above depth gadgets decls a.nextName
      (secondEntry before a.after) second b) :
    Receipt cfg scope offset above depth gadgets decls serial before (.ite predicate first second)
      (output before serial index a b) where
  tree env := RecordChoiceSyntax.tree env serial index left.tree right.tree
  budget := (left.budget + 2) + (right.budget + 2)
  ports := ⟨_, rfl⟩
  ordered env := (left.ordered env).trans (right.ordered env)
  ready env ready fresh := by
    obtain ⟨_, leftPorts⟩ := left.ports
    obtain ⟨_, rightPorts⟩ := right.ports
    have allocated := right.ready env
      (PlacedRecursiveAllocation.second_ready (left.ready env ready fresh) leftPorts fresh) fresh
    exact PlacedRecursiveAllocation.join_ready
      ⟨allocated.covered, allocated.separated, allocated.room⟩ rightPorts fresh
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    let chosen := ChoiceSyntax.selectedEnvironment env (ChoiceSpine.yesName serial)
      (ChoiceSpine.noName serial)
      (predicate.eval ctx.env
        ctx.aenv)
    have equivalent : EnvironmentTransport.Equivalent chosen env :=
      ChoiceSyntax.selected_equivalent env _ _ _ (names serial).1 (names serial).2
    have chosenValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above chosen
        ctx before.core c := fun c member ↦
      equivalent.symm.scoped_sparse (valid c member)
    have chosenFloors : ∀ c ∈ inputs,
        ScopedResourceContext.Invariant cfg chosen offset before.core c :=
      fun c member ↦ equivalent.symm.scoped_resources (floors c member)
    have chosenTracked : ∀ c ∈ inputs, Tracks chosen before.records c.records :=
      fun c member ↦ RecursiveContextTransport.tracks equivalent.symm (tracked c member)
    have chosenHeld : SymbolicSelectorRange.Holds chosen scope := by
      intro bound member
      simpa only [equivalent.eval] using! held bound member
    have chosenNames := RecursiveChoice.fresh_transport equivalent.symm names
    have chosenReady := PlacedRecursiveAllocation.transport equivalent.symm ready
    have leftOrder := left.ordered chosen
    have rightOrder := right.ordered chosen
    obtain ⟨_, leftPorts⟩ := left.ports
    obtain ⟨_, rightPorts⟩ := right.ports
    obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
    have count := ProductionPredicate.scope_sound (valid input member).exact.scope indexed
    have selectedSpine := RecordChoiceSyntax.selected_spine env serial index left.tree
      right.tree _ count
    cases selected : predicate.eval ctx.env
        ctx.aenv with
    | true =>
        obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ :=
          left.histories chosen ctx inputs
          nonempty
          chosenValid chosenFloors chosenTracked chosenReady fresh data positive rounds
          chosenHeld chosenNames fuel
        refine ⟨after, ?_, ?_, ?_, ?_, ?_⟩
        · change SparseReplay.Derivation _ _ _ _
            (DynamicPreparationMatch.spine
              (RecordChoiceSyntax.tree env serial index left.tree right.tree)) _
          rw [selectedSpine]
          simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
            ite_true, chosen] using! replay
        · intro c member
          exact equivalent.scoped_sparse
            (ScopedChoiceContext.left_return (before := erase before.core)
              (right := erase b.after.core)
              (erase_valid (validAfter c member)) leftPorts
              (newerRecords := []) rfl
              rightOrder.2.2.2)
        · intro c member
          have active := ScopedChoiceContext.resources_advance (floorsAfter c member) rightOrder
          exact equivalent.scoped_resources
            ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
              active.syndromeFloor, active.names⟩
        · intro c member
          obtain ⟨initial, present, history⟩ := histories c member
          exact ⟨initial, present, RecursiveRecordChoice.left
            (RecursiveContextTransport.extension equivalent history) _⟩
        · intro c member
          obtain ⟨initial, present, family, delta⟩ := ports c member
          exact ⟨initial, present, family, ScopedPortHistory.transport equivalent
            (ScopedPortHistory.choice_left delta b.after.core)⟩
    | false =>
        have entry : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above chosen
            ctx (secondEntry before a.after).core c :=
          fun c member ↦ ScopedChoiceContext.second_entry (chosenValid c member) leftOrder.2.2.2
        have entryFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg chosen offset
            (secondEntry before a.after).core c :=
          fun c member ↦ ScopedChoiceContext.resources_advance (chosenFloors c member) leftOrder
        obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ :=
          right.histories chosen ctx inputs
          nonempty
          entry entryFloors chosenTracked
          (PlacedRecursiveAllocation.second_ready (left.ready chosen chosenReady fresh)
            leftPorts fresh) fresh data positive rounds chosenHeld chosenNames fuel
        refine ⟨after, ?_, ?_, ?_, ?_, ?_⟩
        · change SparseReplay.Derivation _ _ _ _
            (DynamicPreparationMatch.spine
              (RecordChoiceSyntax.tree env serial index left.tree right.tree)) _
          rw [selectedSpine]
          simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
            Bool.false_eq_true, ite_false, chosen] using! replay
        · intro c member
          exact equivalent.scoped_sparse
            (ScopedChoiceContext.right_return (before := erase before.core)
              (left := erase a.after.core)
              (erase_valid (validAfter c member)) rightPorts
              (newerRecords := []) rfl)
        · intro c member
          have active := floorsAfter c member
          exact equivalent.scoped_resources
            ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
              active.syndromeFloor, active.names⟩
        · intro c member
          obtain ⟨initial, present, history⟩ := histories c member
          exact ⟨initial, present, RecursiveRecordChoice.right
            (RecursiveContextTransport.extension equivalent history) _⟩
        · intro c member
          obtain ⟨initial, present, family, delta⟩ := ports c member
          exact ⟨initial, present, family, ScopedPortHistory.transport equivalent
            (ScopedPortHistory.choice_right delta a.after.core)⟩
  decoded env targetGadgets fuel := ⟨RecordChoiceSyntax.decoding env serial index
    (fun env ↦ left.decoding env targetGadgets fuel)
    (fun env ↦ right.decoding env targetGadgets fuel)⟩

#verify_clean certificate

end FormalRV.Compile.RecordCompilerChoice
