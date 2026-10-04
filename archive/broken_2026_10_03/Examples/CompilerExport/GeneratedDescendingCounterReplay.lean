import FormalRV.Examples.CompilerExport.GeneratedDescendingCounter
import FormalRV.Compile.CounterRecordSummary

/-! Universal source replay for the saved descending fixture's counter-positioned body.
The initial caller state suffices: both binder entries, allocation readiness, lexical bounds,
resource separation, intermediate cursors and exact returned record histories are derived. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingCounterReplay

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingReturnFixture (target)
open GeneratedDescendingCaller (body hi first)
open GeneratedDescendingCounter (before compiled positioned scope)
open ScopedResourceWindows (bases position)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

def current (env : Environment) (i : Nat) :=
  LoopPairContext.environment env "rv_d0" "i" i (env.eval hi - 1 - i)

theorem start_bases (env : Environment) (i : Nat) :
    bases (current env i) offset (position before.core) = ⟨i * 3, i * 2, 0, 1⟩ := by
  change (⟨0 + (current env i).eval (.mul (.var "rv_d0") (.lit 3)),
    0 + (current env i).eval (.mul (.var "rv_d0") (.lit 2)), 0, 1⟩ : ReservationTraversal.Bases) = _
  simp [current, LoopPairContext.environment, Environment.eval, nexpr_eval,
    EnvironmentTransport.bind, List.lookup]

theorem end_bases (env : Environment) (i : Nat) :
    bases (current env i) offset (position compiled.1.after.core) =
      ⟨i * 3 + 3, i * 2 + 2, 0, 1⟩ := by
  change (⟨0 + ((current env i).eval (.mul (.var "rv_d0") (.lit 3)) + 3 + 0),
    0 + ((current env i).eval (.mul (.var "rv_d0") (.lit 2)) + 2), 0, 1⟩ :
      ReservationTraversal.Bases) = _
  simp [current, LoopPairContext.environment, Environment.eval, nexpr_eval,
    EnvironmentTransport.bind, List.lookup]

theorem ready (env : Environment) :
    PlacedAllocation.Ready env offset.logical 0 before.core.position.bindings := by
  have initial : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  have result := first.2.ready env initial (by decide)
  exact ⟨result.covered, result.separated, result.room⟩

theorem lexical (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    SymbolicSelectorRange.Holds (current env i) scope := by
  intro bound member
  have choices : bound = ⟨"i", .lit 0, hi⟩ ∨ bound = ⟨"rv_d0", .lit 0, hi⟩ := by
    simpa only [scope, List.mem_cons, List.not_mem_nil, or_false] using member
  rcases choices with rfl | rfl <;>
    simp [current, LoopPairContext.environment, Environment.eval, nexpr_eval,
      EnvironmentTransport.bind, hi, List.lookup] at inside ⊢ <;> omega

theorem initial (env : Environment) (c : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
      first.1.after.core c)
    (floors : ScopedResourceContext.Invariant cfg env offset first.1.after.core c)
    (tracked : RecursiveRecordSummary.Tracks env first.1.after.records c.records) :
    ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) before.core c ∧
      ScopedResourceContext.Invariant cfg (current env 0) offset before.core c ∧
      RecursiveRecordSummary.Tracks (current env 0) before.records c.records := by
  let masked := RecordContextLoopReentry.entry [] body first.1.after first.1.after.core
  obtain ⟨maskedValid, maskedFloors, maskedTracked⟩ := RecordContextLoopReentry.initial cfg env
    (CheckedExecution.sourceContext env) [] body offset 0 first.1.after first.1.after.core c
    valid floors tracked (ReservationTraversal.Ordered.refl _)
  obtain ⟨counterValid, counterFloors⟩ := ScopedLoopBinderContext.enter_context env
    (CheckedExecution.sourceContext env) "rv_d0" 0 cfg offset 0 masked.core masked.core c rfl rfl
    (by decide +kernel) (by decide) maskedValid maskedFloors (by
      change ReservationTraversal.Ordered ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩
      exact ReservationTraversal.Ordered.refl _)
  obtain ⟨entered, resources⟩ := ScopedLoopBinderContext.enter_context
    (EnvironmentTransport.bind env "rv_d0" 0)
    (CheckedExecution.sourceContext (EnvironmentTransport.bind env "rv_d0" 0)) "i"
    (env.eval hi - 1 - 0) cfg offset 0 masked.core before.core c rfl rfl
    (by decide +kernel) (by decide) counterValid counterFloors (by
      change ReservationTraversal.Ordered ⟨0, 0, 0, 1⟩
        (bases (current env 0) offset (position before.core))
      rw [start_bases]
      exact ReservationTraversal.Ordered.refl _)
  refine ⟨entered, resources, ?_⟩
  exact (LoopPairContext.tracks env "rv_d0" "i" 0 (env.eval hi - 1 - 0) before.records
    (by decide +kernel) (by decide +kernel)).mpr maskedTracked

def summaryCandidate := CounterRecordSummary.generate "rv_d0" "i" hi
  (RecursiveRecordExtension.since before.records compiled.1.after.records)

theorem summary_accepted : summaryCandidate.isSome = true := by decide +kernel

def summary := CounterRecordSummary.summary "rv_d0" "i" hi
  (RecursiveRecordExtension.since before.records compiled.1.after.records)

def returned : RecordContextLowering.State :=
  ⟨RecordContextLoopReturn.core "rv_d0" (.lit 0) hi (.lit 0) 1 first.1.after.core before.core
    compiled.1.after.core, .seq first.1.after.records summary⟩

theorem returned_bases (env : Environment) :
    bases env offset (position returned.core) = ⟨env.eval hi * 3, env.eval hi * 2, 0, 1⟩ := by
  dsimp only [returned]
  rw [RecordContextLoopReturn.positions env "rv_d0" (.lit 0) hi (.lit 0) offset 1
    first.1.after.core before.core compiled.1.after.core (by decide) (by decide +kernel)]
  have count : env.eval (.lit 0) + (env.eval hi - env.eval (.lit 0)) = env.eval hi := by
    simp [Environment.eval, nexpr_eval]
  rw [count]
  change ⟨0 + (EnvironmentTransport.bind env "rv_d0" (env.eval hi)).eval
      (.mul (.var "rv_d0") (.lit 3)),
    0 + (EnvironmentTransport.bind env "rv_d0" (env.eval hi)).eval
      (.mul (.var "rv_d0") (.lit 2)), 0, 1⟩ = (⟨_, _, _, _⟩ : ReservationTraversal.Bases)
  simp [Environment.eval, nexpr_eval, EnvironmentTransport.bind]

theorem returned_ready (env : Environment) :
    PlacedAllocation.Ready env offset.logical 0 returned.core.position.bindings := by
  have initial : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  have original := first.2.ready env initial (by decide)
  have allocation := ScopedLoopReservation.ready original (by decide : 0 < 1) (.lit 0) hi
    (.lit 0) before.core compiled.1.after.core
  exact ⟨allocation.covered, allocation.separated, allocation.room⟩

theorem return_context (env : Environment) (input final : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
      first.1.after.core input)
    (kept : SourceEffects.Keeps ⟨false, true, false⟩ input.matching final.matching)
    (last : ScopedSparseReplay.Invariant cfg offset 0 (current env (env.eval hi - 1))
      (CheckedExecution.sourceContext (current env (env.eval hi - 1))) compiled.1.after.core final)
    (floors : ScopedResourceContext.Invariant cfg (current env (env.eval hi - 1)) offset
      compiled.1.after.core final) :
    ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
      returned.core final ∧ ScopedResourceContext.Invariant cfg env offset returned.core final := by
  have positive : 0 < env.eval hi := by change 0 < env.eval (.var "n") + 1; omega
  have same : bases (current env (env.eval hi - 1)) offset (position compiled.1.after.core) =
      bases env offset (position returned.core) := by
    rw [end_bases, returned_bases]
    congr 1 <;> omega
  have logical := congrArg ReservationTraversal.Bases.logical same
  have record := congrArg ReservationTraversal.Bases.record same
  have physical := congrArg ReservationTraversal.Bases.physical same
  have syndrome := congrArg ReservationTraversal.Bases.syndrome same
  refine ⟨⟨last.bound.trans (le_of_eq logical), ?_⟩, ?_⟩
  · refine ⟨⟨valid.exact.scope.scalars, valid.exact.scope.arrays,
      valid.exact.scope.placement, ?_⟩, RecordFamilies.Tracks.empty _ _, rfl,
      last.exact.family, last.exact.data⟩
    change SymbolicPorts.Tracks env final.family
      (ScopedPortRelocation.erase (first.1.after.core.position.bindings.ports.map
        (ScopedPortRelocation.move offset.logical 0))) final.addressing.ancilla
    have family : final.family = input.family := kept.family
    have active : final.addressing.ancilla = input.addressing.ancilla := kept.ports rfl
    rw [family, active]
    exact valid.exact.scope.ports
  · exact ⟨fun pair member ↦ (floors.recordCeiling pair member).trans (le_of_eq record),
      fun pair member ↦ (floors.physicalFloor pair member).trans (le_of_eq physical),
      fun pair member ↦ (floors.recordFloor pair member).trans (le_of_eq record),
      fun pair member ↦ (floors.syndromeFloor pair member).trans (le_of_eq syndrome), floors.names⟩

theorem replay (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) first.1.after.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset first.1.after.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env first.1.after.records c.records)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ outputs, SparseReplay.Derivation cfg.code target.mergedDecls inputs
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
        (.forRangeDown "i" (.add (.var "n") (.lit 1)) body))
      (DynamicPreparationMatch.spine (DescendingCounterSyntax.tree compiled.2 env "rv_d0" "i" hi))
      outputs ∧
      (∀ final ∈ outputs, ∃ initial ∈ inputs,
        RecursiveRecordHistory.Execution env summary initial.records final.records) ∧
      (∀ c ∈ outputs, ScopedSparseReplay.Invariant cfg offset 0 env
        (CheckedExecution.sourceContext env) returned.core c) ∧
      (∀ c ∈ outputs, ScopedResourceContext.Invariant cfg env offset returned.core c) := by
  have initialConditions := fun c member ↦ initial env c (valid c member) (floors c member)
    (tracked c member)
  obtain ⟨cursors, origin, _, _, steps, execution, finalValid⟩ :=
    RecordCompilerCounterExecution.histories
    compiled.2 env (CheckedExecution.sourceContext env) "rv_d0" "i"
    (by funext name; exact SourceScope.scalar_lookup _ _) hi (.add (.var "n") (.lit 1)) rfl
    (by decide) GeneratedDescendingCounter.counter_fresh rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide)
    (fun i _ ↦ ready (current env i)) (by decide) (by decide) (by decide) (by decide)
    (fun i inside ↦ lexical env i inside)
    (fun i _ ↦ ScopedLoopEnvironment.names _ "i" _ (by decide)
      (ScopedLoopEnvironment.names env "rv_d0" i (by decide) names)) fuel
    (fun i _ ↦ by
      change ReservationTraversal.Ordered
        (bases (current env i) offset (position compiled.1.after.core))
        (bases (current env (i + 1)) offset (position before.core))
      rw [end_bases, start_bases]
      simp [ReservationTraversal.Ordered, Nat.add_mul]) inputs nonempty
    (fun c member ↦ (initialConditions c member).1)
    (fun c member ↦ (initialConditions c member).2.1)
    (fun c member ↦ (initialConditions c member).2.2)
  have histories := (summaryCandidate.get summary_accepted).down.returned env cursors
    (fun i inside ↦ (steps i inside).2)
  rw [origin] at histories
  have preserved := SparseSourceEffects.inferred execution
  have returnedContexts (c : Cursor) (member : c ∈ cursors (env.eval hi)) :
      ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
        returned.core c ∧ ScopedResourceContext.Invariant cfg env offset returned.core c := by
    obtain ⟨input, present, kept⟩ := preserved c member
    have last := finalValid (by change 0 < env.eval (.var "n") + 1; omega) c member
    exact return_context env input c (valid input present) kept last.1 last.2
  exact ⟨_, execution, histories, fun c member ↦ (returnedContexts c member).1,
    fun c member ↦ (returnedContexts c member).2⟩

#verify_clean start_bases
#verify_clean end_bases
#verify_clean ready
#verify_clean lexical
#verify_clean initial
#verify_clean summary_accepted
#verify_clean returned_bases
#verify_clean returned_ready
#verify_clean return_context
#verify_clean replay

end FormalRV.CompilerExportTests.GeneratedDescendingCounterReplay
