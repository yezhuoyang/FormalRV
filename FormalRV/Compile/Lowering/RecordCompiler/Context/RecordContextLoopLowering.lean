import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLoopExecution

/-!
# Retained loops with recursive record-context bodies

This module generates checked positions for a retained loop whose body uses recursive record contexts: `lower`
produces a `Result`, with `Result.entry`, `Result.summary`, `Result.program` and `Result.tree`. Both body
passes use the program dispatcher; the first pass only proposes resource pitches, and the second receipt
supplies execution, syntax and exact recursive histories (`Result.initial_context`, `Result.initial_ready`,
`Result.correct`, `Result.certifies`).
-/

namespace FormalRV.Compile.RecordContextLoopLowering

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output Lowered)
open RecordContextLoopReentry (entry)
open LoopBinderContext (environment)
open RecursiveRecordSummary (Tracks)
open EnvironmentTransport (bind)

structure Result (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST) where
  positioned : ScopedSequenceRecords.State
  body : Output
  lowered : Lowered cfg (⟨binder, lo, hi⟩ :: scope) offset above depth gadgets decls serial
    (entry gadgets source caller positioned) source body
  budget : ScopedLoopBudget.Certificate binder lo hi offset caller.core
    (entry gadgets source caller positioned).core body.after.core
  unused : ScopedLoopBinderContext.free binder offset above
    (entry gadgets source caller positioned).core = true
  recordFree : RecursiveRecordBinderContext.free binder
    (entry gadgets source caller positioned).records = true
  baseFree : IndexScope.absent binder cfg.base = true
  admission : PlacedLoopAdmission.stable binder offset.logical
    (entry gadgets source caller positioned).core.position.bindings = true
  fresh : above < depth
  hygiene : ScopedLoopEnvironment.check binder hi scope = true
  ledger : (entry gadgets source caller positioned).core.position.bindings.ledger =
    caller.core.position.bindings.ledger

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST) :
    Option (Result cfg scope offset above depth serial caller gadgets decls binder lo hi source) :=
    do
  let available := ⟨binder, lo, hi⟩ :: scope
  let probe ← RecordContextLowering.lower cfg available offset above depth serial
    (entry gadgets source caller (ScopedLoopLowering.zeroPosition caller.core)) gadgets decls source
  let pitches ← ScopedLoopLowering.suggest binder lo hi probe.1.after.core
  let positioned := ScopedLoopLowering.place binder lo pitches caller.core
  let compiled ← RecordContextLowering.lower cfg available offset above depth serial
    (entry gadgets source caller positioned) gadgets decls source
  let budget ← ScopedLoopBudget.generate binder lo hi offset caller.core
    (entry gadgets source caller positioned).core compiled.1.after.core
  if unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source caller positioned).core = true then
    if recordFree : RecursiveRecordBinderContext.free binder
        (entry gadgets source caller positioned).records = true then
      if baseFree : IndexScope.absent binder cfg.base = true then
        if admission : PlacedLoopAdmission.stable binder offset.logical
            (entry gadgets source caller positioned).core.position.bindings = true then
          if fresh : above < depth then
            if hygiene : ScopedLoopEnvironment.check binder hi scope = true then
              return ⟨positioned, compiled.1, compiled.2, budget, unused, recordFree, baseFree,
                admission, fresh, hygiene, rfl⟩
            else none
          else none
        else none
      else none
    else none
  else none

def Result.entry (result :
    Result cfg scope offset above depth serial caller gadgets decls binder lo hi source) :=
  RecordContextLoopReentry.entry gadgets source caller result.positioned

def Result.summary (result :
    Result cfg scope offset above depth serial caller gadgets decls binder lo hi source) :=
  RecursiveRecordSummary.Summary.range binder lo hi
    (RecursiveRecordExtension.since result.entry.records result.body.after.records)

def Result.program (result :
    Result cfg scope offset above depth serial caller gadgets decls binder lo hi source) :=
  RecordContextLoopExecution.program result.body.instructions binder lo hi

def Result.tree
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) := RecordContextLoopExecution.tree result.lowered env binder lo hi

theorem Result.initial_context
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx caller.core cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset caller.core cursor)
    (tracked : Tracks env caller.records cursor.records) :
    ScopedSparseReplay.Invariant cfg offset above (bind env binder (env.eval lo))
      (LoopSourceContext.bind ctx binder (env.eval lo)) result.entry.core cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder (env.eval lo)) offset result.entry.core
        cursor ∧ Tracks (bind env binder (env.eval lo)) result.entry.records cursor.records := by
  obtain ⟨masked, resources, retained⟩ := RecordContextLoopReentry.initial cfg env ctx gadgets
    source offset above caller caller.core cursor valid floors tracked
    (ReservationTraversal.Ordered.refl _)
  have entered := ScopedLoopBinderContext.enter_context env ctx binder (env.eval lo) cfg offset
    above (RecordContextLoopReentry.entry gadgets source caller caller.core).core result.entry.core
    cursor rfl rfl
    result.unused result.baseFree masked resources (by
      unfold Result.entry
      rw [result.budget.initial env]
      exact ReservationTraversal.Ordered.refl _)
  exact ⟨entered.1, entered.2,
    (RecursiveRecordBinderContext.tracks env binder (env.eval lo) _ result.recordFree).mpr retained⟩

theorem Result.initial_ready
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready (bind env binder (env.eval lo)) offset.logical above
      result.entry.core.position.bindings := by
  let masked := (RecordContextLoopReentry.entry gadgets source caller caller.core).core
  have maskedReady : PlacedAllocation.Ready env offset.logical above masked.position.bindings :=
    ScopedEffectLoopEntry.ready ready (newer := []) rfl result.fresh
  have stable : PlacedLoopAdmission.stable binder offset.logical masked.position.bindings =
      true := by
    have stable := result.admission
    unfold PlacedLoopAdmission.stable at stable ⊢
    simpa only [result.ledger] using! stable
  have entered := PlacedLoopAdmission.enter env binder (env.eval lo) offset.logical above
    masked.position.bindings stable result.budget.logical.initialFree maskedReady
  have ledger : result.entry.core.position.bindings.ledger = masked.position.bindings.ledger :=
    result.ledger
  refine ⟨?_, ?_, ?_⟩
  · simpa only [OriginAllocationLedger.Covers, ledger] using! entered.covered
  · simpa only [ledger] using! entered.separated
  · intro r member
    have room := entered.room r (by simpa only [ledger] using! member)
    unfold Result.entry
    rw [result.budget.logical.initial env]
    change (bind env binder (env.eval lo)).eval r.band.hi ≤
      (bind env binder (env.eval lo)).eval offset.logical +
        (bind env binder (env.eval lo)).eval caller.core.position.bindings.next at room
    simpa only [LoopBinderContext.eval_free env binder _ caller.core.position.bindings.next
      result.budget.logical.initialFree] using! room

theorem Result.correct
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) (ctx : Instrument.Context)
    (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, Tracks env caller.records c.records) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordHistory.Execution env result.summary initial.records final.records) ∧
      ∀ c ∈ after, Tracks env (.seq caller.records result.summary) c.records := by
  have entered := fun c member ↦ result.initial_context env ctx c (valid c member)
    (floors c member) (tracked c member)
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope result.hygiene
    result.budget.logical.lowerFree held names
  have iterationReady := PlacedLoopAdmission.iterations env binder lo offset.logical
    caller.core.position.bindings.next result.budget.logical.bound.upper above
    result.entry.core.position.bindings result.admission result.budget.logical.lowerFree
    result.budget.logical.initialFree result.budget.logical.bound.upper_free
    result.budget.logical.layout (result.initial_ready env ready)
  obtain ⟨cursors, origin, _, steps⟩ := RecordContextLoopExecution.histories result.lowered env ctx
    binder (env.eval lo) (env.eval hi - env.eval lo) result.unused result.recordFree result.baseFree
    (fun i _ ↦ iterationReady i) result.fresh data positive rounds
    (fun i inside ↦ (lexical i inside).1) (fun i inside ↦ (lexical i inside).2) fuel
    (fun i inside ↦ result.budget.ordered env i inside) inputs nonempty
    (fun c member ↦ (entered c member).1) (fun c member ↦ (entered c member).2.1)
    (fun c member ↦ (entered c member).2.2)
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have replay := RecordContextLoopExecution.source_range result.lowered env ctx
    (valid input member).exact.scope.scalars (valid input member).exact.scope.arrays binder
    sourceLo sourceHi lo hi loweredLo loweredHi fuel cursors (fun i inside ↦ (steps i inside).1)
  have histories := RecordContextLoopExecution.range_records env binder lo hi
    (RecursiveRecordExtension.since result.entry.records result.body.after.records) cursors
    (fun i inside ↦ (steps i inside).2)
  rw [origin] at replay histories
  refine ⟨_, replay, histories, ?_⟩
  intro c member
  obtain ⟨initial, present, execution⟩ := histories c member
  exact execution.tracks (tracked initial present)

noncomputable def Result.decoding
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets (result.lowered.budget + 2) fuel
      (CheckedExecution.targetContext env) [result.program] (result.tree env) :=
  RecordContextLoopExecution.decoding result.lowered env binder lo hi targetGadgets fuel

theorem Result.certifies
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) (ctx : Instrument.Context)
    (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, Tracks env caller.records c.records) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs
        (SourceExecution.expand gadgets fuel ctx (.forRange binder sourceLo sourceHi source))
        (result.tree env) = some certificate ∧
      (∀ c ∈ certificate.after, Tracks env (.seq caller.records result.summary) c.records) ∧
      ∀ targetGadgets budget targetFuel, result.lowered.budget + 2 ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) [result.program] = .ok (result.tree env) := by
  obtain ⟨after, replay, _, histories⟩ := result.correct env ctx sourceLo sourceHi loweredLo
    loweredHi ready data positive rounds held names inputs nonempty valid floors tracked fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, ending.symm ▸ histories, ?_⟩
  intro targetGadgets budget targetFuel enough
  exact TargetFuel.expand_le targetGadgets _ _ enough (Nat.zero_le targetFuel)
    (result.decoding env targetGadgets 0).expands

#verify_clean Result.initial_context
#verify_clean Result.initial_ready
#verify_clean Result.correct
#verify_clean Result.decoding
#verify_clean Result.certifies

end FormalRV.Compile.RecordContextLoopLowering
