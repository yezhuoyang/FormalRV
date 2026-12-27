import FormalRV.Compile.Lowering.RecordCompiler.Counter.RecordCompilerCounterLowering
import FormalRV.Compile.Lowering.RecordCompiler.Descending.RecordCompilerDescendingExecution

/-!
# Caller return and receipt of an accepted counter loop

This module gives the complete caller return and a common compiler receipt for accepted counter-loop lowering:
`summary`, `core` and `after` describe the returned state, `positions`, `ready`, `histories` and `correct`
prove it, and `output` and `certificate` package the receipt. All source histories, resource frontiers,
active-port branches and target decoding are derived from the checked body passes and the generated budget and
record certificates.
-/

namespace FormalRV.Compile.RecordCompilerCounterReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)
open RecordCompilerCounterLowering (Result)
open ScopedResourceWindows (bases position)
open RecordCompilerDescendingExecution (ExitBounds)
open LoopPairContext (environment context)

theorem histories
    (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment) (ctx : Instrument.Context) (sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (indexed : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k)
    (rounds : 0 < cfg.code.d) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel : Nat) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ env.eval hi, cursors i ≠ []) ∧
      SparseReplay.Derivation cfg.code decls inputs
        (SourceExecution.expand [] fuel ctx (.forRangeDown binder sourceHi source))
        (DynamicPreparationMatch.spine
          (DescendingCounterSyntax.tree result.lowered env counter binder hi))
        (cursors (env.eval hi)) ∧
      (∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
        RecursiveRecordHistory.Execution (environment env counter binder i (env.eval hi - 1 - i))
          (RecursiveRecordExtension.since result.entry.records result.body.after.records)
          before.records final.records) ∧
      (∀ i < env.eval hi, ScopedPortHistory.Branches
        (environment env counter binder i (env.eval hi - 1 - i)) offset.logical above
        result.entry.core.position.bindings.ports result.body.after.core.position.bindings.ports
        (cursors i) (cursors (i + 1))) ∧
      (0 < env.eval hi → ∀ c ∈ cursors (env.eval hi),
        ScopedSparseReplay.Invariant cfg offset above
          (environment env counter binder (env.eval hi - 1) 0)
          (context ctx counter binder (env.eval hi - 1) 0) result.body.after.core c ∧
        ScopedResourceContext.Invariant cfg
          (environment env counter binder (env.eval hi - 1) 0) offset
          result.body.after.core c) := by
  have entered := fun c member ↦ result.initial_context env ctx c (valid c member)
    (floors c member) (tracked c member)
  obtain ⟨input, present⟩ := List.exists_mem_of_ne_nil inputs nonempty
  obtain ⟨cursors, origin, inhabited, invariants, steps, replay, finalValid⟩ :=
    RecordCompilerCounterExecution.histories result.lowered env ctx counter binder
      (valid input present).exact.scope.scalars hi sourceHi indexed result.budget.upperFree
      result.sourceFree (valid input present).exact.scope.arrays result.unused result.counterUnused
      result.counterRecords result.counterBase result.recordFree result.baseFree
      (fun i inside ↦ result.iteration_ready env ready i inside) result.fresh data positive rounds
      (fun i inside ↦ (result.lexical env held names i inside).1)
      (fun i inside ↦ (result.lexical env held names i inside).2) fuel
      (fun i inside ↦ result.budget.ordered env i inside) inputs nonempty
      (fun c member ↦ by simpa only [Nat.sub_zero] using! (entered c member).1)
      (fun c member ↦ by simpa only [Nat.sub_zero] using! (entered c member).2.1)
      (fun c member ↦ by simpa only [Nat.sub_zero] using! (entered c member).2.2)
  refine ⟨cursors, origin, inhabited, replay, fun i inside ↦ (steps i inside).2, ?_, ?_⟩
  · intro i inside
    exact result.lowered.portHistory (environment env counter binder i (env.eval hi - 1 - i))
      (context ctx counter binder i (env.eval hi - 1 - i)) (cursors i)
      (inhabited i (by omega)) (fun c member ↦ (invariants i inside c member).1)
      (fun c member ↦ (invariants i inside c member).2.1)
      (fun c member ↦ (invariants i inside c member).2.2)
      (result.iteration_ready env ready i inside) result.fresh data positive rounds
      (result.lexical env held names i inside).1 (result.lexical env held names i inside).2 fuel
      (steps i inside).1
  · simpa only [Nat.sub_self] using! finalValid

def summary (result :
    Result cfg scope offset above depth serial caller decls counter binder hi source) :=
  CounterRecordSummary.summary counter binder hi
    (RecursiveRecordExtension.since result.entry.records result.body.after.records)

def core (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (returnDepth : Nat) : ScopedSequenceRecords.State :=
  let allocation := ScopedLoopReservation.close caller.core.position.bindings returnDepth (.lit 0)
    hi result.budget.bound.logical.bound.upper result.entry.core result.body.after.core
  ⟨⟨{ allocation with records := [] },
    { result.budget.exit with
      serial := result.body.after.core.position.position.serial }⟩,
    ⟨[], rfl⟩⟩

def after
    (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (returnDepth : Nat) : State :=
  ⟨core result returnDepth, .seq caller.records (summary result)⟩

theorem positions
    (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (returnDepth : Nat) (env : Environment) :
    bases env offset (position (core result returnDepth)) =
      bases env offset result.budget.exit := by
  simp only [core, bases, position, ScopedRecursiveContext.entry, ScopedLoopReservation.close,
    ScopedLoopReservation.next, ScopedCounterBudget.Certificate.exit,
    ScopedDescendingBudget.Certificate.exit,
    BoundedDescendingSlot.exit, Environment.eval, nexpr_eval, Nat.sub_zero]

theorem ready
    (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (returnDepth : Nat) (env : Environment) (fresh : above < returnDepth)
    (valid : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready env offset.logical above (core result returnDepth).position.bindings :=
  let returned := ScopedLoopReservation.ready valid fresh (.lit 0) hi
    result.budget.bound.logical.bound.upper result.entry.core result.body.after.core
  ⟨returned.covered, returned.separated, returned.room⟩

theorem correct
    (result : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment) (ctx : Instrument.Context) (sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (indexed : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k)
    (rounds : 0 < cfg.code.d) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel returnDepth : Nat) :
    ∃ outputs, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand [] fuel ctx (.forRangeDown binder sourceHi source))
      (DynamicPreparationMatch.spine
          (DescendingCounterSyntax.tree result.lowered env counter binder hi)) outputs ∧
      (∀ c ∈ outputs, ScopedSparseReplay.Invariant cfg offset above env ctx
        (after result returnDepth).core c) ∧
      (∀ c ∈ outputs, ScopedResourceContext.Invariant cfg env offset
        (after result returnDepth).core c) ∧
      (∀ final ∈ outputs, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env caller.records (after result returnDepth).records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above caller.core.position.bindings.ports
        (after result returnDepth).core.position.bindings.ports inputs outputs := by
  obtain ⟨cursors, origin, _, replay, recordSteps, portSteps, finalValid⟩ :=
    histories result env ctx sourceHi indexed ready data
      positive rounds held names inputs nonempty valid floors tracked fuel
  have records := result.history.returned env cursors recordSteps
  have ports := ScopedLoopPortHistory.returned
    (fun i ↦ environment env counter binder i (env.eval hi - 1 - i)) env
    result.entry.core result.body.after.core offset.logical above returnDepth (.lit 0) hi
    cursors (by simpa only [Environment.eval, nexpr_eval, Nat.sub_zero] using! portSteps)
    caller.core.position.bindings.ports
  simp only [Environment.eval, nexpr_eval, Nat.sub_zero] at ports
  rw [origin] at records ports
  obtain ⟨input, inputMember⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have bounds (c : Cursor) (member : c ∈ cursors (env.eval hi)) :
      ExitBounds env (bases env offset result.budget.exit) c ∧
        c.family = "LogicalAncilla" ∧ c.addressing.dataFamily = cfg.dataFamily := by
    by_cases zero : env.eval hi = 0
    · rw [zero, origin] at member
      rw [result.budget.empty env zero]
      exact ⟨⟨(valid c member).bound, (floors c member).recordCeiling,
        (floors c member).physicalFloor, (floors c member).recordFloor,
        (floors c member).syndromeFloor⟩, (valid c member).exact.family,
        (valid c member).exact.data⟩
    · obtain ⟨last, resources⟩ := finalValid (by omega) c member
      have ordered := result.budget.finish env (env.eval hi - 1) (by omega)
      simp only [Nat.sub_self] at ordered
      exact ⟨⟨last.bound.trans ordered.2.2.2,
        fun pair member ↦ (resources.recordCeiling pair member).trans ordered.2.1,
        fun pair member ↦ (resources.physicalFloor pair member).trans ordered.1,
        fun pair member ↦ (resources.recordFloor pair member).trans ordered.2.1,
        fun pair member ↦ (resources.syndromeFloor pair member).trans ordered.2.2.1⟩,
        last.exact.family, last.exact.data⟩
  have returned (c : Cursor) (member : c ∈ cursors (env.eval hi)) :
      ScopedSparseReplay.Invariant cfg offset above env ctx (core result returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (core result returnDepth) c := by
    obtain ⟨bounded, family, dataFamily⟩ := bounds c member
    have equality := positions result returnDepth env
    have logical := congrArg ReservationTraversal.Bases.logical equality
    have record := congrArg ReservationTraversal.Bases.record equality
    have physical := congrArg ReservationTraversal.Bases.physical equality
    have syndrome := congrArg ReservationTraversal.Bases.syndrome equality
    obtain ⟨initial, present, delta⟩ := ports c member
    have ports := RecordContextLoopReturn.tracked_ports delta
      (valid initial present).exact.scope.ports
    refine ⟨⟨bounded.allocation.trans (le_of_eq logical.symm), ?_⟩, ?_⟩
    · exact ⟨⟨(valid input inputMember).exact.scope.scalars,
        (valid input inputMember).exact.scope.arrays,
        (valid input inputMember).exact.scope.placement, ports⟩,
        RecordFamilies.Tracks.empty _ _, rfl, family, dataFamily⟩
    · exact ⟨fun pair member ↦ record.symm ▸ bounded.records pair member,
        fun pair member ↦ physical.symm ▸ bounded.physical pair member,
        fun pair member ↦ record.symm ▸ bounded.classical pair member,
        fun pair member ↦ syndrome.symm ▸ bounded.syndrome pair member,
        (floors input inputMember).names⟩
  refine ⟨_, replay, fun c member ↦ (returned c member).1,
    fun c member ↦ (returned c member).2, ?_, ports⟩
  intro final member
  obtain ⟨initial, present, history⟩ := records final member
  exact ⟨initial, present, .push .same history⟩


def output (result : Result cfg scope offset above (depth + 1) serial caller decls counter binder
    hi source) : Output :=
  ⟨after result depth,
    [DescendingCounterSyntax.program result.body.instructions counter binder hi],
    result.body.nextName⟩

def certificate
    (result : Result cfg scope offset above (depth + 1) serial caller decls
      counter binder hi source)
    (indexed : SourceIndex.lower sourceHi = some hi) :
    Receipt cfg scope offset above depth [] decls serial caller
      (.forRangeDown binder sourceHi source) (output result) where
  tree env := DescendingCounterSyntax.tree result.lowered env counter binder hi
  budget := result.lowered.budget + 3
  ports := by
    change ∃ newer, ScopedLoopPortReturn.ports _ _ _ _ _ _ = _
    unfold ScopedLoopPortReturn.ports
    split
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩
  ordered env := by
    change ReservationTraversal.Ordered _ (bases env offset (position (core result depth)))
    rw [positions result depth env]
    exact result.budget.growth env
  ready env valid fresh := ready result depth env fresh valid
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel :=
    correct result env ctx sourceHi indexed ready data positive rounds held names inputs nonempty
      valid floors tracked fuel depth
  decoded env targetGadgets fuel :=
    ⟨DescendingCounterSyntax.decoding result.lowered env counter binder hi targetGadgets fuel⟩

#verify_clean histories
#verify_clean positions
#verify_clean ready
#verify_clean correct
#verify_clean certificate

end FormalRV.Compile.RecordCompilerCounterReturn
