import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerIteration

/-!
# Retained-loop compilation over a recursive body compiler

This module compiles retained loops parameterized by the recursive body compiler: `lower` produces a `Result`
whose probe and positioned passes both return compositional receipts (`Result.entry`, `Result.summary`,
`Result.program`, `Result.tree`). `Result.initial_context`, `Result.initial_ready`, `ready`, `leave` and
`correct` construct iteration histories and caller returns, and `output` and `certificate` give a receipt
consumable by the same compiler at the next nesting level.
-/

namespace FormalRV.Compile.RecordCompilerLoop

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry)
open RecordContextLoopReturn (core positions tracked_ports)
open LoopBinderContext (environment)
open RecursiveRecordSummary (Tracks)
open ScopedResourceWindows (bases position)
open EnvironmentTransport (bind)

structure Result (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST) where
  positioned : ScopedSequenceRecords.State
  body : Output
  lowered : Receipt cfg (⟨binder, lo, hi⟩ :: scope) offset above depth gadgets decls serial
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
    (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST)
    (compileBody : (before : State) → Option (Σ output,
      Receipt cfg (⟨binder, lo, hi⟩ :: scope) offset above depth gadgets decls serial before source
        output)) :
    Option (Result cfg scope offset above depth serial caller gadgets decls binder lo hi source) :=
    do
  let probe ← compileBody
    (entry gadgets source caller (ScopedLoopLowering.zeroPosition caller.core))
  let pitches ← ScopedLoopLowering.suggest binder lo hi probe.1.after.core
  let positioned := ScopedLoopLowering.place binder lo pitches caller.core
  let compiled ← compileBody (entry gadgets source caller positioned)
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
    (env : Environment) := RecordCompilerIteration.tree result.lowered env binder lo hi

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

noncomputable def Result.decoding
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi source)
    (env : Environment) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets (result.lowered.budget + 2) fuel
      (CheckedExecution.targetContext env) [result.program] (result.tree env) :=
  RecordCompilerIteration.decoding result.lowered env binder lo hi targetGadgets fuel

def after (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) : State :=
  ⟨core binder lo hi result.budget.logical.bound.upper returnDepth caller.core result.entry.core
    result.body.after.core, .seq caller.records result.summary⟩

theorem ready (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) (env : Environment) (fresh : above < returnDepth)
    (valid : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready env offset.logical above
      (after result returnDepth).core.position.bindings :=
  let returned := ScopedLoopReservation.ready valid fresh lo hi result.budget.logical.bound.upper
    result.entry.core result.body.after.core
  ⟨returned.covered, returned.separated, returned.room⟩

theorem leave (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (valid : ScopedSparseReplay.Invariant cfg offset above
      (bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      (LoopSourceContext.bind ctx binder (env.eval lo + (env.eval hi - env.eval lo)))
      result.entry.core cursor)
    (floors : ScopedResourceContext.Invariant cfg
      (bind env binder (env.eval lo + (env.eval hi - env.eval lo))) offset result.entry.core cursor)
    (ports : SymbolicPorts.Tracks env cursor.family
      (ScopedLoopBinderContext.ports offset above (after result returnDepth).core)
      cursor.addressing.ancilla) :
    ScopedSparseReplay.Invariant cfg offset above env ctx (after result returnDepth).core cursor ∧
      ScopedResourceContext.Invariant cfg env offset (after result returnDepth).core cursor := by
  have same := positions env binder lo hi result.budget.logical.bound.upper offset returnDepth
    caller.core result.entry.core result.body.after.core result.budget.offsetFree
    result.budget.returnLayout
  have logical := congrArg ReservationTraversal.Bases.logical same
  have physical := congrArg ReservationTraversal.Bases.physical same
  have record := congrArg ReservationTraversal.Bases.record same
  have syndrome := congrArg ReservationTraversal.Bases.syndrome same
  refine ⟨⟨valid.bound.trans (le_of_eq logical.symm), ?_⟩, ?_⟩
  · exact ⟨⟨scalars, arrays, by
      simpa only [LoopBinderContext.eval_free env binder _ cfg.base result.baseFree] using!
        valid.exact.scope.placement, ports⟩, RecordFamilies.Tracks.empty _ _, rfl,
      valid.exact.family, valid.exact.data⟩
  · exact ⟨fun pair member ↦ record.symm ▸ floors.recordCeiling pair member,
      fun pair member ↦ physical.symm ▸ floors.physicalFloor pair member,
      fun pair member ↦ record.symm ▸ floors.recordFloor pair member,
      fun pair member ↦ syndrome.symm ▸ floors.syndromeFloor pair member, floors.names⟩

theorem correct
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (env : Environment) (ctx : Instrument.Context)
    (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ []) (returnDepth : Nat)
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel : Nat) :
    ∃ outputs, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) outputs ∧
      (∀ c ∈ outputs, ScopedSparseReplay.Invariant cfg offset above env ctx
        (after result returnDepth).core c) ∧
      (∀ c ∈ outputs, ScopedResourceContext.Invariant cfg env offset
        (after result returnDepth).core c) ∧
      (∀ final ∈ outputs, ∃ initial ∈ inputs,
        RecursiveRecordHistory.Execution env result.summary initial.records final.records) ∧
      (∀ c ∈ outputs,
        RecursiveRecordSummary.Tracks env (after result returnDepth).records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above caller.core.position.bindings.ports
        (after result returnDepth).core.position.bindings.ports inputs outputs := by
  have entered := fun c member ↦ result.initial_context env ctx c (valid c member)
    (floors c member) (tracked c member)
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope result.hygiene
    result.budget.logical.lowerFree held names
  have iterationReady := PlacedLoopAdmission.iterations env binder lo offset.logical
    caller.core.position.bindings.next result.budget.logical.bound.upper above
    result.entry.core.position.bindings result.admission result.budget.logical.lowerFree
    result.budget.logical.initialFree result.budget.logical.bound.upper_free
    result.budget.logical.layout (result.initial_ready env ready)
  obtain ⟨cursors, origin, invariants, steps⟩ := RecordCompilerIteration.histories result.lowered
    env ctx binder (env.eval lo) (env.eval hi - env.eval lo) result.unused result.recordFree
    result.baseFree (fun i _ ↦ iterationReady i) result.fresh data positive rounds
    (fun i inside ↦ (lexical i inside).1) (fun i inside ↦ (lexical i inside).2) fuel
    (fun i inside ↦ result.budget.ordered env i inside) inputs nonempty
    (fun c member ↦ (entered c member).1) (fun c member ↦ (entered c member).2.1)
    (fun c member ↦ (entered c member).2.2)
  have portSteps (i : Nat) (inside : i < env.eval hi - env.eval lo) :=
    result.lowered.portHistory (environment env binder (env.eval lo) i)
      (LoopSourceContext.iteration ctx binder (env.eval lo) i) (cursors i)
      (invariants i (Nat.le_of_lt inside)).1
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).1)
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).2.1)
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).2.2)
      (iterationReady i) result.fresh data positive rounds (lexical i inside).1
      (lexical i inside).2 fuel (steps i inside).1
  have ports := ScopedLoopPortHistory.returned
    (fun i ↦ environment env binder (env.eval lo) i) env result.entry.core result.body.after.core
    offset.logical above returnDepth lo hi cursors portSteps caller.core.position.bindings.ports
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have replay := RecordCompilerIteration.source_range result.lowered env ctx
    (valid input member).exact.scope.scalars (valid input member).exact.scope.arrays binder
    sourceLo sourceHi lo hi loweredLo loweredHi fuel cursors (fun i inside ↦ (steps i inside).1)
  have histories := RecordContextLoopExecution.range_records env binder lo hi
    (RecursiveRecordExtension.since result.entry.records result.body.after.records) cursors
    (fun i inside ↦ (steps i inside).2)
  rw [origin] at replay ports histories
  have returned (c : Cursor) (member : c ∈ cursors (env.eval hi - env.eval lo)) :
      ScopedSparseReplay.Invariant cfg offset above env ctx (after result returnDepth).core c ∧
        ScopedResourceContext.Invariant cfg env offset (after result returnDepth).core c := by
    obtain ⟨initial, present, delta⟩ := ports c member
    exact leave result returnDepth env ctx c (valid input ‹input ∈ inputs›).exact.scope.scalars
      (valid input ‹input ∈ inputs›).exact.scope.arrays
      ((invariants _ le_rfl).2 c member).1 ((invariants _ le_rfl).2 c member).2.1
      (tracked_ports delta (valid initial present).exact.scope.ports)
  refine ⟨_, replay, fun c member ↦ (returned c member).1,
    (fun c member ↦ (returned c member).2), histories, ?_, ports⟩
  intro c member
  obtain ⟨initial, present, execution⟩ := histories c member
  exact execution.tracks (tracked initial present)

def output (result : Result cfg scope offset above (depth + 1) serial caller gadgets decls binder
    lo hi source) : Output :=
  ⟨after result depth, [result.program], result.body.nextName⟩

def certificate
    (result : Result cfg scope offset above (depth + 1) serial caller gadgets decls binder lo hi
      source)
    (indexedLo : SourceIndex.lower sourceLo = some lo)
    (indexedHi : SourceIndex.lower sourceHi = some hi) :
    Receipt cfg scope offset above depth gadgets decls serial caller
      (.forRange binder sourceLo sourceHi source) (output result) where
  tree := result.tree
  budget := result.lowered.budget + 2
  ports := by
    change ∃ newer, ScopedLoopPortReturn.ports _ _ _ _ _ _ = _
    unfold ScopedLoopPortReturn.ports
    split
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩
  ordered env := by
    change ReservationTraversal.Ordered _
      (bases env offset (position (core binder lo hi result.budget.logical.bound.upper depth
        caller.core result.entry.core result.body.after.core)))
    rw [positions env binder lo hi result.budget.logical.bound.upper offset depth caller.core
      result.entry.core result.body.after.core result.budget.offsetFree result.budget.returnLayout]
    obtain ⟨head, logical⟩ := Bool.and_eq_true_iff.mp result.budget.offsetFree
    obtain ⟨head, syndrome⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp head
    exact ⟨ScopedProgramGrowth.slot result.budget.physical env offset.physical physical _,
      ScopedProgramGrowth.slot result.budget.record env offset.record record _,
      ScopedProgramGrowth.slot result.budget.syndrome env offset.syndrome syndrome _,
      ScopedProgramGrowth.slot result.budget.logical env offset.logical logical _⟩
  ready env valid fresh := ready result depth env fresh valid
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    obtain ⟨after, replay, finalValid, finalFloors, histories, _, ports⟩ :=
      correct result env ctx _ _ indexedLo indexedHi ready data positive rounds held names inputs
        nonempty depth valid floors tracked fuel
    refine ⟨after, replay, finalValid, finalFloors, ?_, ports⟩
    intro final member
    obtain ⟨initial, present, history⟩ := histories final member
    exact ⟨initial, present, .push .same history⟩
  decoded env targetGadgets fuel := ⟨result.decoding env targetGadgets fuel⟩

#verify_clean lower
#verify_clean Result.initial_context
#verify_clean Result.initial_ready
#verify_clean Result.decoding
#verify_clean ready
#verify_clean leave
#verify_clean correct
#verify_clean certificate

end FormalRV.Compile.RecordCompilerLoop
