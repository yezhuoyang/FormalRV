import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordConditional
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramRecords
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordExtension
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramGrowth
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordGuard
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveContextTransport
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordChoice
import FormalRV.Compile.Lowering.RecordCompiler.RecordChoiceSyntax

/-!
# Record-context program compiler for conditional frames

This module defines the program compiler that accumulates recursive record histories in its `State` and
consumes them when lowering conditional frames: `lower` builds the inductive derivation `Lowered`, with
`extend`, `guarded`, `secondEntry` and `choice` updating the state. Admitted blocks and retained ranges supply
their generated summaries, and sequences thread both resource state and record context. `Lowered.ports`,
`Lowered.records`, `Lowered.ordered` and `Lowered.ready` describe the output, and `Lowered.correct`,
`Lowered.correct_histories` and `Lowered.certifies` give replay, exact histories and the compiler receipt.
-/

namespace FormalRV.Compile.RecordContextLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Gadget)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecursiveRecordSummary (Summary Tracks)

structure State where
  core : ScopedSequenceRecords.State
  records : Summary

def initial (offset : ProgramRelocation.Offsets) (above : Nat)
    (core : ScopedSequenceRecords.State) : State :=
  ⟨core, RecursiveRecordHistory.fromScoped offset.record above core.records.exports⟩

structure Output where
  after : State
  instructions : List Prog
  nextName : Nat

def extend (before : State)
    (d : ScopedProgramLowering.Lowered cfg scope offset above depth gadgets decls serial
      before.core source output) : Output :=
  ⟨⟨output.after, .seq before.records (ScopedProgramRecords.summary d)⟩,
    output.instructions, output.nextName⟩

def guarded (before : State) (result : RecursiveRecordGuard.Result scope before.records site)
    (body : Output) : Output :=
  ⟨⟨ScopedGuardReturn.close before.core body.after.core,
      .seq before.records (.optional
        (RecursiveRecordExtension.since before.records body.after.records))⟩,
    [result.program body.instructions], body.nextName⟩

def secondEntry (before left : State) : State :=
  ⟨ScopedChoiceContext.secondEntry before.core left.core, before.records⟩

def choice (before : State) (serial : Nat) (guard : FormalRV.QEC.Parametric.IdxExpr)
    (left right : Output) : Output :=
  ⟨⟨ScopedChoiceContext.join before.core left.after.core right.after.core,
      RecursiveRecordChoice.join before.records left.after.records right.after.records⟩,
    RecordChoiceSyntax.instructions serial guard left.instructions right.instructions,
    right.nextName⟩

inductive Lowered : LocalLowering.Config → List SymbolicSelectorRange.Bound →
    ProgramRelocation.Offsets → Nat → Nat → PPMGadgetEnv → List (String × String × Nat) →
    Nat → State → QParamPPMAST → Output → Type where
  | block (body : ScopedProgramLowering.Lowered cfg scope offset above depth gadgets decls serial
      before.core source output) :
      Lowered cfg scope offset above depth gadgets decls serial before source (extend before body)
  | conditional (result : RecursiveRecordConditional.Result cfg scope
        before.core.position.bindings.ports before.records site factors) :
      Lowered cfg scope offset above depth gadgets decls serial before
        (.cond site (.frameP factors))
        ⟨before, [.stmt (result.instruction offset above)], serial⟩
  | guard {cfg : LocalLowering.Config} {scope : List SymbolicSelectorRange.Bound}
      {offset : ProgramRelocation.Offsets} {above depth : Nat} {gadgets : PPMGadgetEnv}
      {decls : List (String × String × Nat)} {serial : Nat} {before : State} {site : CSite}
      {source : QParamPPMAST} {output : Output}
      (result : RecursiveRecordGuard.Result scope before.records site)
      (body : Lowered cfg scope offset above depth gadgets decls serial before source output) :
      Lowered cfg scope offset above depth gadgets decls serial before (.cond site source)
        (guarded before result output)
  | choice {serial : Nat} {before : State} {predicate : FormalRV.Shor.Program.GateLang.GPred}
      {index : FormalRV.QEC.Parametric.IdxExpr} {first second : QParamPPMAST} {a b : Output}
      (indexed : ProductionPredicate.lower predicate = some index)
      (left : Lowered cfg scope offset above depth gadgets decls (serial + 1) before first a)
      (right : Lowered cfg scope offset above depth gadgets decls a.nextName
        (secondEntry before a.after) second b) :
      Lowered cfg scope offset above depth gadgets decls serial before (.ite predicate first second)
        (choice before serial index a b)
  | embed (indexed : SourceIndex.lower sourceOffset = some index)
      (body : Lowered (cfg.embedded index) scope offset above depth gadgets decls serial
        before source output) :
      Lowered cfg scope offset above depth gadgets decls serial before
        (.embed sourceOffset source) output
  | seq (left : Lowered cfg scope offset above depth gadgets decls serial before first a)
      (right : Lowered cfg scope offset above depth gadgets decls a.nextName a.after second b) :
      Lowered cfg scope offset above depth gadgets decls serial before (.app first second)
        ⟨b.after, a.instructions ++ b.instructions, b.nextName⟩

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (before : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (source : QParamPPMAST) :
    Option (Σ output, Lowered cfg scope offset above depth gadgets decls serial
      before source output) :=
  match source with
  | .embed sourceOffset source =>
      match indexed : SourceIndex.lower sourceOffset with
      | none => none
      | some index => do
          let body ← lower (cfg.embedded index) scope offset above depth serial before gadgets
            decls source
          return ⟨_, .embed indexed body.2⟩
  | .ite predicate first second =>
      match indexed : ProductionPredicate.lower predicate with
      | none => none
      | some _index => do
          let left ← lower cfg scope offset above depth (serial + 1) before gadgets decls first
          let right ← lower cfg scope offset above depth left.1.nextName
            (secondEntry before left.1.after) gadgets decls second
          return ⟨_, .choice indexed left.2 right.2⟩
  | .app first second => do
      let left ← lower cfg scope offset above depth serial before gadgets decls first
      let right ← lower cfg scope offset above depth left.1.nextName left.1.after gadgets
        decls second
      return ⟨_, .seq left.2 right.2⟩
  | .cond site (.frameP factors) => do
      let result ← (RecursiveRecordConditional.lower cfg scope before.core.position.bindings.ports
        before.records site factors).toOption
      return ⟨_, .conditional result⟩
  | .cond site source => do
      let result ← (RecursiveRecordGuard.lower scope before.records site).toOption
      let body ← lower cfg scope offset above depth serial before gadgets decls source
      return ⟨_, .guard result body.2⟩
  | source => do
      let body ← ScopedProgramLowering.lower cfg scope offset above depth serial before.core
        gadgets decls source
      return ⟨_, .block body.2⟩

def Lowered.tree (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) (env : Environment) : GuardedTargetExecution.Action :=
  match d with
  | .block body => body.tree env
  | .embed _ body => body.tree env
  | .conditional result => .seq (.atom (result.action offset above env)) .skip
  | .guard result body => .seq (.guard [result.band.at env] (body.tree env)) .skip
  | @Lowered.choice _ _ _ _ _ _ _ serial _ _ index _ _ _ _ _ left right =>
      RecordChoiceSyntax.tree env serial index left.tree right.tree
  | .seq left right => TargetContinuation.attach (left.tree env) (right.tree env)

def Lowered.budget (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) : Nat :=
  match d with
  | .block body => body.budget
  | .embed _ body => body.budget
  | .conditional _ => 2
  | .guard _ body => body.budget + 2
  | .choice _ left right => (left.budget + 2) + (right.budget + 2)
  | .seq left right => left.budget + right.budget

theorem initial_tracked
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx core cursor) :
    Tracks env (initial offset above core).records cursor.records := by
  apply RecursiveRecordHistory.of_tracked
  simpa only [ScopedRecordContext.Tracks, ScopedRecordContext.placed,
    ScopedRecordOrigins.erase, List.map_map, Function.comp_def] using! valid.exact.records

theorem Lowered.ports (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) :
    ∃ newer, output.after.core.position.bindings.ports =
      newer ++ before.core.position.bindings.ports := by
  induction d with
  | block body => exact ScopedProgramGrowth.ports body
  | embed indexed body ih => exact ih
  | conditional result => exact ⟨[], rfl⟩
  | guard result body ih | choice indexed left right ia ib => exact ⟨_, rfl⟩
  | seq left right ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨b ++ a, by simpa only [List.append_assoc, ha] using! hb⟩

theorem Lowered.records (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) :
    ∃ newer, output.after.core.records.exports = newer ++ before.core.records.exports := by
  induction d with
  | block body => exact ScopedProgramGrowth.records body
  | embed indexed body ih => exact ih
  | conditional result => exact ⟨[], rfl⟩
  | guard result body ih | choice indexed left right ia ib => exact ⟨_, rfl⟩
  | seq left right ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨b ++ a, by simpa only [List.append_assoc, ha] using! hb⟩

theorem Lowered.ordered (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) (env : Environment) :
    ReservationTraversal.Ordered
      (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before.core))
      (ScopedResourceWindows.bases env offset
        (ScopedResourceWindows.position output.after.core)) := by
  induction d with
  | block body => exact ScopedProgramGrowth.ordered body env
  | embed indexed body ih => exact ih
  | conditional result => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | guard result body ih => exact ih
  | choice indexed left right ia ib => exact ia.trans ib
  | seq left right ia ib => exact ia.trans ib

theorem Lowered.ready (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) :
    PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings := by
  induction d with
  | block body => exact body.ready env ready fresh
  | embed indexed body ih => exact ih ready fresh
  | conditional result => exact ready
  | guard result body ih =>
      obtain ⟨_, shape⟩ := body.ports
      exact PlacedControlReplay.guard_ready (ih ready fresh) shape fresh
  | choice indexed left right ia ib =>
      obtain ⟨_, leftShape⟩ := left.ports
      obtain ⟨_, rightShape⟩ := right.ports
      exact PlacedRecursiveAllocation.join_ready
        (ib (PlacedRecursiveAllocation.second_ready (ia ready fresh) leftShape fresh) fresh)
        rightShape fresh
  | seq left right ia ib => exact ib (ia ready fresh) fresh

theorem Lowered.correct_histories_context
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records := by
  induction d generalizing env ctx inputs with
  | block body =>
      obtain ⟨after, replay, finalValid, finalFloors, histories⟩ :=
        ScopedProgramRecords.correct_context
        body env ctx inputs nonempty valid floors ready fresh data positive rounds held names fuel
      refine ⟨after, replay, finalValid, finalFloors, ?_⟩
      intro final member
      obtain ⟨initial, present, executed⟩ := histories final member
      exact ⟨initial, present, .push .same executed⟩
  | embed indexed body ih =>
      obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ :=
        ih env (ctx.embedded _) inputs nonempty
          (fun c member ↦ ⟨(valid c member).bound,
            ScopedEmbeddingContext.enter (valid c member).exact indexed⟩)
          (fun c member ↦ ScopedEmbeddingContext.resources_enter (floors c member) _)
          tracked ready fresh data positive rounds held names
      obtain ⟨input, inputMember⟩ := List.exists_mem_of_ne_nil inputs nonempty
      refine ⟨after, ?_, ?_, ?_, histories⟩
      · simpa only [tree, SourceComposition.expansion, SourceExecution.expandBody] using! replay
      · intro c member
        exact ⟨(validAfter c member).bound,
          ScopedEmbeddingContext.leave (validAfter c member).exact
            (valid input inputMember).exact.scope.placement⟩
      · intro c member
        exact ScopedEmbeddingContext.resources_leave (floorsAfter c member)
  | conditional result =>
      refine ⟨inputs, ?_, valid, floors, fun c member ↦ ⟨c, member, .same⟩⟩
      simpa only [tree, DynamicPreparationMatch.spine, List.append_nil] using!
        result.replay inputs valid positive held tracked
  | @guard cfg scope offset above depth gadgets decls serial before site source output
      result body ih =>
      obtain ⟨taken, replay, validAfter, floorsAfter, histories⟩ :=
        ih env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held names
      have bound : SparseReplay.ceiling (body.tree env) ≤
          ScopedSparseReplay.boundary env offset output.after.core := by
        rw [← SparseReplay.top_spine]
        exact replay.ceiling_bound nonempty (fun c member ↦ (validAfter c member).bound)
      let amount := fun c : Cursor ↦ SparseReplay.ceiling (body.tree env) - c.reserved
      have growth := body.ordered env
      obtain ⟨_, portShape⟩ := body.ports
      obtain ⟨_, recordShape⟩ := body.records
      refine ⟨taken ++ inputs.map (SparseReplay.advance amount), ?_, ?_, ?_, ?_⟩
      · simp only [tree, DynamicPreparationMatch.spine, List.append_nil,
          SourceComposition.expansion, SourceExecution.expandBody]
        rw [SourceComposition.expansion] at replay
        exact SparseReplay.Derivation.guard replay
          (fun c member ↦ result.lookup (valid c member) held (tracked c member))
      · intro c member
        rcases List.mem_append.mp member with member | member
        · exact ScopedSparseGuard.taken (validAfter c member) portShape recordShape
        · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
          apply ScopedSparseGuard.skipped (valid input inputMember) _ growth.2.2.2
          have old : input.reserved ≤ ScopedSparseReplay.boundary env offset output.after.core :=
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
        · obtain ⟨initial, present, extension⟩ := histories c member
          exact ⟨initial, present, extension.taken⟩
        · obtain ⟨initial, present, rfl⟩ := List.mem_map.mp member
          exact ⟨initial, present, RecursiveRecordExtension.skipped env _ _ initial.records⟩
  | @choice cfg scope offset above depth gadgets decls serial before predicate index first second
      a b indexed left right ia ib =>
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
      obtain ⟨_, leftRecords⟩ := left.records
      obtain ⟨_, rightPorts⟩ := right.ports
      obtain ⟨_, rightRecords⟩ := right.records
      obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
      have count := ProductionPredicate.scope_sound (valid input member).exact.scope indexed
      have selectedSpine := RecordChoiceSyntax.selected_spine env serial index left.tree
        right.tree _ count
      cases selected : predicate.eval ctx.env
          ctx.aenv with
      | true =>
          obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ := ia chosen ctx inputs
            nonempty
            chosenValid chosenFloors chosenTracked chosenReady fresh data positive rounds
            chosenHeld chosenNames
          refine ⟨after, ?_, ?_, ?_, ?_⟩
          · simp only [tree]
            rw [selectedSpine]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              ite_true, chosen] using! replay
          · intro c member
            exact equivalent.scoped_sparse
              (ScopedChoiceContext.left_return (validAfter c member) leftPorts leftRecords
                rightOrder.2.2.2)
          · intro c member
            exact equivalent.scoped_resources
              (ScopedChoiceContext.resources_advance (floorsAfter c member) rightOrder)
          · intro c member
            obtain ⟨initial, present, history⟩ := histories c member
            exact ⟨initial, present, RecursiveRecordChoice.left
              (RecursiveContextTransport.extension equivalent history) _⟩
      | false =>
          have entry : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above chosen
              ctx (secondEntry before a.after).core c :=
            fun c member ↦ ScopedChoiceContext.second_entry (chosenValid c member) leftOrder.2.2.2
          have entryFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg chosen offset
              (secondEntry before a.after).core c :=
            fun c member ↦ ScopedChoiceContext.resources_advance (chosenFloors c member) leftOrder
          obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ := ib chosen ctx inputs
            nonempty
            entry entryFloors chosenTracked
            (PlacedRecursiveAllocation.second_ready (left.ready chosen chosenReady fresh)
              leftPorts fresh) fresh data positive rounds chosenHeld chosenNames
          refine ⟨after, ?_, ?_, ?_, ?_⟩
          · simp only [tree]
            rw [selectedSpine]
            simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
              Bool.false_eq_true, ite_false, chosen] using! replay
          · intro c member
            exact equivalent.scoped_sparse
              (ScopedChoiceContext.right_return (validAfter c member) rightPorts rightRecords)
          · intro c member
            have active := floorsAfter c member
            exact equivalent.scoped_resources
              ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
                active.syndromeFloor, active.names⟩
          · intro c member
            obtain ⟨initial, present, history⟩ := histories c member
            exact ⟨initial, present, RecursiveRecordChoice.right
              (RecursiveContextTransport.extension equivalent history) _⟩
  | seq left right ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftTracked⟩ :=
        ia env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held names
      obtain ⟨after, rightReplay, rightValid, rightFloors, rightTracked⟩ :=
        ib env ctx middle (leftReplay.nonempty nonempty) leftValid leftFloors (by
          intro c member
          obtain ⟨initial, present, extension⟩ := leftTracked c member
          exact extension.tracks (tracked initial present))
          (left.ready env ready fresh) fresh data positive rounds held names
      refine ⟨after, ?_, rightValid, rightFloors, ?_⟩
      · simpa only [tree, TargetContinuation.spine_attach, SourceComposition.expansion,
          SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
      · intro final member
        obtain ⟨previous, present, second⟩ := rightTracked final member
        obtain ⟨initial, earlier, first⟩ := leftTracked previous present
        exact ⟨initial, earlier, first.trans second⟩

theorem Lowered.correct_histories
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records := by
  exact d.correct_histories_context env (CheckedExecution.sourceContext env) inputs nonempty
    valid floors tracked ready fresh data positive rounds held names fuel

theorem Lowered.correct_context (d : Lowered cfg scope offset above depth gadgets decls serial
    before
    source output) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty :
      inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      ∀ c ∈ after, Tracks env output.after.records c.records := by
  obtain ⟨after, replay, finalValid, finalFloors, histories⟩ := d.correct_histories_context env ctx
    inputs
    nonempty valid floors tracked ready fresh data positive rounds held names fuel
  refine ⟨after, replay, finalValid, finalFloors, ?_⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := histories final member
  exact extension.tracks (tracked initial present)

theorem Lowered.correct (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      ∀ c ∈ after, Tracks env output.after.records c.records := by
  exact d.correct_context env (CheckedExecution.sourceContext env) inputs nonempty valid floors
    tracked ready fresh data positive rounds held names fuel

noncomputable def Lowered.decoding
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (targetGadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets d.budget fuel (CheckedExecution.targetContext env)
      output.instructions (d.tree env) := by
  induction d generalizing env with
  | block body => exact body.decoding env targetGadgets fuel
  | embed indexed body ih => exact ih env
  | conditional result => exact result.decoding _ _ env targetGadgets fuel
  | guard result body ih => exact result.decoding env (ih env)
  | choice indexed left right ia ib => exact RecordChoiceSyntax.decoding env _ _ ia ib
  | seq left right ia ib => exact TargetContinuation.append (ia env) (ib env)

theorem Lowered.certifies_context
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs
        (SourceExecution.expand gadgets fuel ctx source)
        (d.tree env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env
        ctx output.after.core c) ∧
      (∀ c ∈ certificate.after,
        ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ certificate.after, Tracks env output.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ := d.correct_context env ctx inputs
    nonempty
    valid floors tracked ready fresh data positive rounds held names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, d.ready env ready fresh, ending.symm ▸ validAfter,
    ending.symm ▸ floorsAfter, ending.symm ▸ histories, ?_⟩
  intro targetGadgets budget targetFuel enough
  exact TargetFuel.expand_le targetGadgets _ _ enough (Nat.zero_le targetFuel)
    (d.decoding env targetGadgets 0).expands

theorem Lowered.certifies
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs
        (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env) source)
        (d.tree env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) output.after.core c) ∧
      (∀ c ∈ certificate.after,
        ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ certificate.after, Tracks env output.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  exact d.certifies_context env (CheckedExecution.sourceContext env) inputs nonempty valid floors
    tracked ready fresh data positive rounds held names fuel

#verify_clean lower
#verify_clean initial_tracked
#verify_clean Lowered.ports
#verify_clean Lowered.records
#verify_clean Lowered.ordered
#verify_clean Lowered.ready
#verify_clean Lowered.correct_histories_context
#verify_clean Lowered.correct_histories
#verify_clean Lowered.correct_context
#verify_clean Lowered.correct
#verify_clean Lowered.decoding
#verify_clean Lowered.certifies_context
#verify_clean Lowered.certifies

end FormalRV.Compile.RecordContextLowering
