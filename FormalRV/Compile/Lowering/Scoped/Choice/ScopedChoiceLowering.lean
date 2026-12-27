import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceContext

/-!
# Scoped lowering of parameter choices

This module compiles both parameter-choice arms from the original active bindings into successive reservation
bands: `lower` produces a `Result`, and `lowerThen` a `ThenResult` for a choice followed by a tail.
`Result.correct` and `ThenResult.correct` show that accepted scoped arm lowering constructs the selected
replay and the common return invariant (`Result.after`, `Result.Conditions`, `Result.allocated`,
`Result.imports`); the retained one-trip-loop syntax is a separate decoding obligation.
-/

namespace FormalRV.Compile.ScopedChoiceLowering

open FormalRV.QParamPPM
open ScopedSequenceRecords (State Output)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant boundary)

structure Result (cfg : LocalLowering.Config) (depth : Nat) (before : State)
    (first second : QParamPPMAST) where
  left : Output
  right : Output
  leftProof : ScopedControlLowering.Lowered cfg depth before first left
  rightProof : ScopedControlLowering.Lowered cfg depth
    (ScopedChoiceContext.secondEntry before left.after) second right

def lower (cfg : LocalLowering.Config) (depth : Nat) (before : State)
    (first second : QParamPPMAST) : Except Unit (Result cfg depth before first second) := do
  let left ← ScopedControlLowering.lower cfg depth before first
  let right ← ScopedControlLowering.lower cfg depth
    (ScopedChoiceContext.secondEntry before left.1.after) second
  return ⟨left.1, right.1, left.2, right.2⟩

def Result.after (result : Result cfg depth before first second) : State :=
  ScopedChoiceContext.join before result.left.after result.right.after

def Result.tree (result : Result cfg depth before first second)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) (selected : Bool) :=
  if selected then result.leftProof.tree offset above env
    else result.rightProof.tree offset above env

def Result.Conditions (result : Result cfg depth before first second)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (decls : List (String × String × Nat)) : Prop :=
  result.leftProof.Conditions env offset above decls ∧
    result.rightProof.Conditions env offset above decls

theorem Result.allocated (result : Result cfg depth before first second)
    (valid : ScopedAllocationContext.Allocated env above depth before.position.bindings) :
    ScopedAllocationContext.Allocated env above depth result.after.position.bindings := by
  obtain ⟨_, leftShape⟩ := result.leftProof.ports
  obtain ⟨_, rightShape⟩ := result.rightProof.ports
  exact ScopedChoiceContext.allocated
    (result.rightProof.allocated
      (ScopedChoiceContext.second_allocated (result.leftProof.allocated valid) leftShape))
    rightShape

theorem Result.imports (result : Result cfg depth before first second)
    (valid : OriginAllocationLedger.Imports env above offset before.position.bindings.ledger)
    (fresh : above < depth) :
    OriginAllocationLedger.Imports env above offset result.after.position.bindings.ledger :=
  result.rightProof.imports (result.leftProof.imports valid fresh) fresh

/-- Choice replay and return contexts are generated from the accepted arm receipts. -/
theorem Result.correct (result : Result cfg depth before first second)
    (predicate : FormalRV.Shor.Program.GateLang.GPred)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx (.ite predicate first second))
      (DynamicPreparationMatch.spine
        (result.tree offset above env (predicate.eval ctx.env ctx.aenv))) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx result.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset result.after c) := by
  have leftOrder := (result.leftProof.windows env offset above).ordered
  have rightOrder := (result.rightProof.windows env offset above).ordered
  obtain ⟨_, leftPorts⟩ := result.leftProof.ports
  obtain ⟨_, leftRecords⟩ := result.leftProof.records
  obtain ⟨_, rightPorts⟩ := result.rightProof.ports
  obtain ⟨_, rightRecords⟩ := result.rightProof.records
  cases selected : predicate.eval ctx.env ctx.aenv with
  | true =>
      obtain ⟨after, replay, validAfter, floorsAfter⟩ := ScopedSparseReplay.correct result.leftProof
        cursors nonempty valid floors allocated imports fresh data positive rounds conditions.1
        (gadgets := gadgets) (fuel := fuel)
      refine ⟨after, ?_, ?_, ?_⟩
      · simpa only [tree, selected, ite_true, SourceComposition.expansion,
          SourceExecution.expandBody] using! replay
      · intro c member
        exact ScopedChoiceContext.left_return (validAfter c member) leftPorts leftRecords
          rightOrder.2.2.2
      · intro c member
        exact ScopedChoiceContext.resources_advance (floorsAfter c member) rightOrder
  | false =>
      have entry : ∀ c ∈ cursors, Invariant cfg offset above env ctx
          (ScopedChoiceContext.secondEntry before result.left.after) c :=
        fun c member ↦ ScopedChoiceContext.second_entry (valid c member) leftOrder.2.2.2
      have entryFloors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset
          (ScopedChoiceContext.secondEntry before result.left.after) c :=
        fun c member ↦ ScopedChoiceContext.resources_advance (floors c member) leftOrder
      obtain ⟨after, replay, validAfter, floorsAfter⟩ := ScopedSparseReplay.correct
        result.rightProof
        cursors nonempty entry entryFloors
        (ScopedChoiceContext.second_allocated (result.leftProof.allocated allocated) leftPorts)
        (result.leftProof.imports imports fresh) fresh data positive rounds conditions.2
        (gadgets := gadgets) (fuel := fuel)
      refine ⟨after, ?_, ?_, ?_⟩
      · simpa only [tree, selected, Bool.false_eq_true, ite_false, SourceComposition.expansion,
          SourceExecution.expandBody] using! replay
      · intro c member
        exact ScopedChoiceContext.right_return (validAfter c member) rightPorts rightRecords
      · intro c member
        have active := floorsAfter c member
        exact ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
          active.syndromeFloor, active.names⟩

structure ThenResult (cfg : LocalLowering.Config) (depth : Nat) (before : State)
    (first second tail : QParamPPMAST) where
  choice : Result cfg depth before first second
  ending : Output
  tailProof : ScopedControlLowering.Lowered cfg depth choice.after tail ending

def lowerThen (cfg : LocalLowering.Config) (depth : Nat) (before : State)
    (first second tail : QParamPPMAST) :
    Except Unit (ThenResult cfg depth before first second tail) :=
  do
    let choice ← lower cfg depth before first second
    let ending ← ScopedControlLowering.lower cfg depth choice.after tail
    return ⟨choice, ending.1, ending.2⟩

def ThenResult.tree (result : ThenResult cfg depth before first second tail)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) (selected : Bool) :=
  TargetContinuation.attach (result.choice.tree offset above env selected)
    (result.tailProof.tree offset above env)

theorem ThenResult.correct (result : ThenResult cfg depth before first second tail)
    (predicate : FormalRV.Shor.Program.GateLang.GPred)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.choice.Conditions env offset above decls)
    (tailConditions : result.tailProof.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx (.app (.ite predicate first second) tail))
      (DynamicPreparationMatch.spine
        (result.tree offset above env (predicate.eval ctx.env ctx.aenv))) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx result.ending.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset result.ending.after c) := by
  obtain ⟨middle, choiceReplay, choiceValid, choiceFloors⟩ := result.choice.correct predicate
    cursors nonempty valid floors allocated imports fresh data positive rounds conditions
    (gadgets := gadgets) (fuel := fuel)
  obtain ⟨after, tailReplay, tailValid, tailFloors⟩ := ScopedSparseReplay.correct result.tailProof
    middle (choiceReplay.nonempty nonempty) choiceValid choiceFloors
    (result.choice.allocated allocated) (result.choice.imports imports fresh) fresh data
    positive rounds tailConditions (gadgets := gadgets) (fuel := fuel)
  refine ⟨after, ?_, tailValid, tailFloors⟩
  simpa only [tree, TargetContinuation.spine_attach, SourceComposition.expansion,
    SourceExecution.expandBody] using! SparseReplay.Derivation.seq choiceReplay tailReplay

#verify_clean Result.allocated
#verify_clean Result.imports
#verify_clean Result.correct
#verify_clean ThenResult.correct

end FormalRV.Compile.ScopedChoiceLowering
