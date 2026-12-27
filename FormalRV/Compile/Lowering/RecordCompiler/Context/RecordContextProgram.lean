import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLoopReturn

/-!
# Source sequences across recursive-loop returns

This module compiles source sequences across recursive-loop returns: `lower` builds the inductive derivation
`Lowered`, with `range` wrapping a retained loop. Returned recursive record summaries are authoritative, so
the flat cache need not grow across a retained loop. Loop body receipts come from `RecordContextLoopLowering`,
with its stated body admission. `Lowered.ports`, `Lowered.ordered`, `Lowered.ready`,
`Lowered.correct_histories_context`, `Lowered.correct_context` and `Lowered.certifies_context` give the output
facts and the receipt.
-/

namespace FormalRV.Compile.RecordContextProgram

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Gadget)
open RecordContextLowering (State Output)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecursiveRecordSummary (Tracks)

def range (result : RecordContextLoopLowering.Result cfg scope offset above (depth + 1) serial
    before gadgets decls binder lo hi source) : Output :=
  ⟨RecordContextLoopReturn.after result depth, [result.program], result.body.nextName⟩

inductive Lowered (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) : Nat → State → QParamPPMAST → Output → Type where
  | block (body : RecordContextLowering.Lowered cfg scope offset above depth gadgets decls serial
      before source output) :
      Lowered cfg scope offset above depth gadgets decls serial before source output
  | range (result : RecordContextLoopLowering.Result cfg scope offset above (depth + 1) serial
        before gadgets decls binder lo hi source)
      (indexedLo : SourceIndex.lower sourceLo = some lo)
      (indexedHi : SourceIndex.lower sourceHi = some hi) :
      Lowered cfg scope offset above depth gadgets decls serial before
        (.forRange binder sourceLo sourceHi source) (range result)
  | seq (left : Lowered cfg scope offset above depth gadgets decls serial before first a)
      (right : Lowered cfg scope offset above depth gadgets decls a.nextName a.after second b) :
      Lowered cfg scope offset above depth gadgets decls serial before (.app first second)
        ⟨b.after, a.instructions ++ b.instructions, b.nextName⟩

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (before : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (source : QParamPPMAST) :
    Option (Σ output, Lowered cfg scope offset above depth gadgets decls serial before source
      output) :=
  match source with
  | .app first second => do
      let left ← lower cfg scope offset above depth serial before gadgets decls first
      let right ← lower cfg scope offset above depth left.1.nextName left.1.after gadgets decls
        second
      return ⟨_, .seq left.2 right.2⟩
  | .forRange binder sourceLo sourceHi source =>
      match indexedLo : SourceIndex.lower sourceLo, indexedHi : SourceIndex.lower sourceHi with
      | some lo, some hi => do
          let result ← RecordContextLoopLowering.lower cfg scope offset above (depth + 1) serial
            before gadgets decls binder lo hi source
          return ⟨_, .range result indexedLo indexedHi⟩
      | _, _ => none
  | source => do
      let body ← RecordContextLowering.lower cfg scope offset above depth serial before gadgets
        decls source
      return ⟨_, .block body.2⟩

def Lowered.tree (d : Lowered cfg scope offset above depth gadgets decls serial before source
    output) (env : Environment) : GuardedTargetExecution.Action :=
  match d with
  | .block body => body.tree env
  | .range result _ _ => result.tree env
  | .seq left right => TargetContinuation.attach (left.tree env) (right.tree env)

def Lowered.budget (d : Lowered cfg scope offset above depth gadgets decls serial before source
    output) : Nat :=
  match d with
  | .block body => body.budget
  | .range result _ _ => result.lowered.budget + 2
  | .seq left right => left.budget + right.budget

theorem Lowered.ports (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) :
    ∃ newer, output.after.core.position.bindings.ports =
      newer ++ before.core.position.bindings.ports := by
  induction d with
  | block body => exact body.ports
  | range result indexedLo indexedHi =>
      change ∃ newer, ScopedLoopPortReturn.ports _ _ _ _ _ _ = _
      unfold ScopedLoopPortReturn.ports
      split
      · exact ⟨[], rfl⟩
      · exact ⟨_, rfl⟩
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
  | block body => exact body.ordered env
  | @range serial before binder lo hi source sourceLo sourceHi result indexedLo indexedHi =>
      simp only [RecordContextProgram.range, RecordContextLoopReturn.after]
      rw [RecordContextLoopReturn.positions env binder lo hi result.budget.logical.bound.upper
        offset depth before.core result.entry.core result.body.after.core
        result.budget.offsetFree result.budget.returnLayout]
      obtain ⟨head, logical⟩ := Bool.and_eq_true_iff.mp result.budget.offsetFree
      obtain ⟨head, syndrome⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp head
      exact ⟨ScopedProgramGrowth.slot result.budget.physical env offset.physical physical _,
        ScopedProgramGrowth.slot result.budget.record env offset.record record _,
        ScopedProgramGrowth.slot result.budget.syndrome env offset.syndrome syndrome _,
        ScopedProgramGrowth.slot result.budget.logical env offset.logical logical _⟩
  | seq left right ia ib => exact ia.trans ib

theorem Lowered.ready (d : Lowered cfg scope offset above depth gadgets decls serial before
    source output) (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) :
    PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings := by
  induction d with
  | block body => exact body.ready env ready fresh
  | range result indexedLo indexedHi => exact RecordContextLoopReturn.ready result _ env fresh ready
  | seq left right ia ib => exact ib (ia ready)

theorem Lowered.correct_histories_context
    (d : Lowered cfg scope offset above depth gadgets decls serial
    before source output) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after := by
  induction d generalizing inputs with
  | block body =>
      obtain ⟨after, replay, finalValid, finalFloors, finalTracked⟩ :=
        body.correct_histories_context env ctx
        inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
      exact ⟨after, replay, finalValid, finalFloors, finalTracked,
        RecordContextPorts.of_replay body env ctx inputs nonempty valid floors tracked ready fresh
          data positive rounds held names fuel replay⟩
  | range result indexedLo indexedHi =>
      obtain ⟨after, replay, finalValid, finalFloors, histories, _, ports⟩ :=
        RecordContextLoopReturn.correct result env ctx _ _ indexedLo indexedHi ready data positive
          rounds held names inputs nonempty depth valid floors tracked fuel
      refine ⟨after, replay, finalValid, finalFloors, ?_, ports⟩
      intro final member
      obtain ⟨initial, present, history⟩ := histories final member
      exact ⟨initial, present, .push .same history⟩
  | seq left right ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftTracked, leftPorts⟩ :=
        ia inputs nonempty valid floors tracked ready
      obtain ⟨after, rightReplay, rightValid, rightFloors, rightTracked, rightPorts⟩ :=
        ib middle (leftReplay.nonempty nonempty) leftValid leftFloors (by
          intro c member
          obtain ⟨initial, present, extension⟩ := leftTracked c member
          exact extension.tracks (tracked initial present))
          (left.ready env ready fresh)
      refine ⟨after, ?_, rightValid, rightFloors, ?_, leftPorts.trans rightPorts⟩
      · simpa only [tree, TargetContinuation.spine_attach, SourceComposition.expansion,
          SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
      · intro final member
        obtain ⟨middle, present, second⟩ := rightTracked final member
        obtain ⟨initial, initialMember, first⟩ := leftTracked middle present
        exact ⟨initial, initialMember, first.trans second⟩

theorem Lowered.correct_context (d : Lowered cfg scope offset above depth gadgets decls serial
    before source output) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ after, Tracks env output.after.records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after := by
  obtain ⟨after, replay, finalValid, finalFloors, histories, ports⟩ :=
    d.correct_histories_context env ctx inputs nonempty valid floors tracked ready fresh data
      positive rounds held names fuel
  refine ⟨after, replay, finalValid, finalFloors, ?_, ports⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := histories final member
  exact extension.tracks (tracked initial present)

noncomputable def Lowered.decoding
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (targetGadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets d.budget fuel (CheckedExecution.targetContext env)
      output.instructions (d.tree env) := by
  induction d with
  | block body => exact body.decoding env targetGadgets fuel
  | range result indexedLo indexedHi => exact result.decoding env targetGadgets fuel
  | seq left right ia ib => exact TargetContinuation.append ia ib

theorem Lowered.certifies_context
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs (SourceExecution.expand gadgets fuel ctx source)
        (d.tree env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env ctx
        output.after.core c) ∧
      (∀ c ∈ certificate.after,
        ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ certificate.after, Tracks env output.after.records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs certificate.after ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  obtain ⟨after, replay, validAfter, floorsAfter, trackedAfter, ports⟩ := d.correct_context env ctx
    inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, d.ready env ready fresh, ending.symm ▸ validAfter,
    ending.symm ▸ floorsAfter, ending.symm ▸ trackedAfter, ending.symm ▸ ports, ?_⟩
  intro targetGadgets budget targetFuel enough
  exact TargetFuel.expand_le targetGadgets _ _ enough (Nat.zero_le targetFuel)
    (d.decoding env targetGadgets 0).expands

#verify_clean lower
#verify_clean Lowered.ports
#verify_clean Lowered.ordered
#verify_clean Lowered.ready
#verify_clean Lowered.correct_histories_context
#verify_clean Lowered.correct_context
#verify_clean Lowered.decoding
#verify_clean Lowered.certifies_context

end FormalRV.Compile.RecordContextProgram
