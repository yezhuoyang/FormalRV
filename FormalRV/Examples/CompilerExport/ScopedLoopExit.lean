import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopExit
import FormalRV.Examples.CompilerExport.ScopedLoopContextExports

/-! The parsed guarded preparation loop returns a complete scoped compiler state. Only the
initial caller invariant is supplied: body entry, branch histories, escaping bindings and the
final resource floors are derived. The target loop remains parametric. -/
namespace FormalRV.CompilerExportTests.ScopedLoopExit

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset positioned start compiled current conditions names_current
  iteration_room before_bases current_index)

def returned := ScopedLoopExitState.close "i" (.lit 0) (.var "n") (.lit 2) offset 0 1 0
  empty start compiled.1.after

theorem layout_accepted : ScopedLoopExitState.layout "i" (.lit 0) (.lit 2) empty start = true := by
  decide +kernel

theorem entry_invariant (env : Environment) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
      empty cursor) :
    ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) start cursor := by
  refine ⟨?_, ⟨⟨?_, rfl, valid.exact.scope.placement, ?_⟩,
    RecordFamilies.Tracks.empty _ _, rfl, valid.exact.family, valid.exact.data⟩⟩
  · simpa [ScopedSparseReplay.boundary, empty, start, ScopedEffectLoopIterations.start,
      ScopedEffectLoopEntry.entry, positioned, offset, Environment.eval, nexpr_eval,
      current, ScopedLoopIterations.environment, EnvironmentTransport.bind] using valid.bound
  · funext name
    exact SourceScope.scalar_lookup _ _
  · exact SymbolicPorts.Tracks.empty _ _ _

theorem entry_floors (env : Environment) (cursor : Cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset empty cursor) :
    ScopedResourceContext.Invariant cfg (current env 0) offset start cursor := by
  have same : ScopedResourceWindows.bases (current env 0) offset
      (ScopedResourceWindows.position start) =
      ScopedResourceWindows.bases env offset (ScopedResourceWindows.position empty) := by
    rw [before_bases, current_index]
    rfl
  have physical := congrArg ReservationTraversal.Bases.physical same
  have record := congrArg ReservationTraversal.Bases.record same
  have syndrome := congrArg ReservationTraversal.Bases.syndrome same
  exact ⟨fun pair member ↦ (floors.recordCeiling pair member).trans (le_of_eq record.symm),
    fun pair member ↦ (floors.physicalFloor pair member).trans (le_of_eq physical.symm),
    fun pair member ↦ (floors.recordFloor pair member).trans (le_of_eq record.symm),
    fun pair member ↦ (floors.syndromeFloor pair member).trans (le_of_eq syndrome.symm),
    floors.names⟩

def budgetCandidate := ScopedLoopBudget.generate "i" (.lit 0) (.var "n") offset
  empty start compiled.1.after

theorem budget_accepted : budgetCandidate.isSome = true := by decide +kernel

def budget := budgetCandidate.get budget_accepted

theorem budget_pitches :
    (budget.physical.bound.upper, budget.record.bound.upper, budget.syndrome.bound.upper,
      budget.logical.bound.upper) = (.lit 3, .lit 2, .lit 0, .lit 2) := rfl

theorem compressed_physical_slot_refused :
    (ScopedLoopBudget.generate "i" (.lit 0) (.var "n") offset empty
      { start with position := { start.position with position :=
          { start.position.position with physical := .mul (.var "i") (.lit 2) } } }
      compiled.1.after).isSome = false := by decide +kernel

theorem loop_replay (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after,
      SparseReplay.Derivation cfg.code GuardComposition.Loop.target.mergedDecls inputs
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
          (GuardComposition.Loop.source.progBody.getD .nop))
        (DynamicPreparationMatch.spine
          (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n"))) after ∧
      ScopedAllocationContext.Allocated env 0 0 returned.position.bindings ∧
      ∀ c ∈ after,
        ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
          returned c ∧ ScopedResourceContext.Invariant cfg env offset returned c := by
  have ready : PlacedAllocation.Ready (current env 0) offset.logical 0
      start.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [start, ScopedEffectLoopIterations.start, ScopedEffectLoopEntry.entry, positioned,
        empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨after, replay, allocated, restored⟩ := ScopedEffectLoopIterations.exit_budgeted compiled.2
    env "i" (.lit 0) (.var "n") (.lit 0) (.var "n") rfl rfl offset 0 empty budget
    (by decide +kernel) (by decide) (by decide +kernel) ready
    (by decide) (by decide) (by decide) (by decide)
    (fun i _ ↦ conditions (current env i)) (fun i _ ↦ names_current env names i)
    inputs nonempty
    (fun c member ↦ entry_invariant env c (valid c member))
    (fun c member ↦ entry_floors env c (floors c member)) 0 (by decide) valid
    (ScopedAllocationContext.allocated_empty env 0 0) (fuel := fuel)
  exact ⟨after, replay, allocated, restored⟩

theorem loop_exit (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls inputs
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
          (GuardComposition.Loop.source.progBody.getD .nop))
        (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n")) =
          some certificate ∧
      ScopedAllocationContext.Allocated env 0 0 returned.position.bindings ∧
      ∀ c ∈ certificate.after,
        ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
          returned c ∧ ScopedResourceContext.Invariant cfg env offset returned c := by
  obtain ⟨after, replay, allocated, restored⟩ := loop_replay env inputs nonempty valid floors
    names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, allocated, ending.symm ▸ restored⟩

theorem terminal_resources (env : Environment) :
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position returned) =
      ⟨env.eval (.var "n") * 3, env.eval (.var "n") * 2, 0, env.eval (.var "n") * 2⟩ := by
  unfold returned
  rw [ScopedLoopExitState.positions env "i" (.lit 0) (.var "n") (.lit 2) offset 0 1 0
    empty start compiled.1.after (by decide) layout_accepted]
  rw [before_bases]
  simp [Environment.eval, nexpr_eval, EnvironmentTransport.bind]

def environment (n : Nat) : Environment := { vars := [("n", n)] }

theorem initial (n : Nat) : ScopedSparseReplay.Invariant cfg offset 0 (environment n)
    (CheckedExecution.sourceContext (environment n)) empty ({} : Cursor) := by
  refine ⟨Nat.zero_le _, ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    rfl

theorem initial_floors (n : Nat) :
    ScopedResourceContext.Invariant cfg (environment n) offset empty ({} : Cursor) := by
  refine ⟨by simp, by simp [environment], by simp [environment], by simp [environment], ?_⟩
  intro serial equal
  have size := congrArg String.length equal
  simp only [String.length_append] at size
  change 15 + serial.repr.length = 14 at size
  omega

theorem initial_names (n : Nat) : ChoiceSpine.Fresh (environment n) := by
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ "n" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.yesName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no : ChoiceSpine.noName serial ≠ "n" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.noName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simp [environment, List.lookup, beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no]

theorem certified_from_empty (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls [({} : Cursor)]
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
          (GuardComposition.Loop.source.progBody.getD .nop))
        (ScopedLoopSyntax.tree compiled.2 (environment n) offset 0 "i" (.lit 0) (.var "n")) =
          some certificate ∧
      ScopedAllocationContext.Allocated (environment n) 0 0 returned.position.bindings ∧
      ∀ c ∈ certificate.after,
        ScopedSparseReplay.Invariant cfg offset 0 (environment n)
          (CheckedExecution.sourceContext (environment n)) returned c ∧
        ScopedResourceContext.Invariant cfg (environment n) offset returned c := by
  apply loop_exit (environment n) [{}] (by simp)
  · intro c member
    obtain rfl := List.mem_singleton.mp member
    exact initial n
  · intro c member
    obtain rfl := List.mem_singleton.mp member
    exact initial_floors n
  · exact initial_names n

theorem wrong_pitch_refused :
    ScopedLoopExitState.layout "i" (.lit 0) (.lit 1) empty start = false := by decide +kernel

theorem bound_offset_refused :
    ScopedLoopExitState.offsetFree "i" { offset with record := .var "i" } = false := by decide

theorem continuation_read (env : Environment) (cursor : Cursor)
    (inside : SymbolicSelectorRange.Holds env ScopedLoopRecordExports.scope)
    (valid : ScopedSparseReplay.Invariant cfg offset 0 env (CheckedExecution.sourceContext env)
      returned cursor) :
    cursor.records.lookup .c (env.eval (.var "j")) =
      some (ScopedLoopRecordExports.pair.1.at env) :=
  ScopedLoopRecordExports.reader_sound env inside cursor.records valid.exact.records

theorem stale_conditional_frame_refused :
    (ScopedFamilyConditional.lower cfg ScopedLoopRecordExports.scope
      returned.position.bindings.ports returned.records.exports
      { idx := .var "j", reg := .c } [{ qubit := .lit 0, kind := .x, reg := .anc }]).isOk =
        false := by decide +kernel

theorem root_imports_need_reentry :
    ¬OriginAllocationLedger.Imports (environment 3) 0 offset.logical
      returned.position.bindings.ledger := by
  intro imports
  have bound := imports
    ⟨0, ⟨.lit 0, .add (.lit 0) (.mul (.sub (.var "n") (.lit 0)) (.lit 2))⟩⟩
    List.mem_cons_self (by decide)
  change 6 ≤ 0 at bound
  omega

#verify_clean layout_accepted
#verify_clean entry_invariant
#verify_clean entry_floors
#verify_clean budget_accepted
#verify_clean budget_pitches
#verify_clean compressed_physical_slot_refused
#verify_clean loop_replay
#verify_clean loop_exit
#verify_clean terminal_resources
#verify_clean initial
#verify_clean initial_floors
#verify_clean initial_names
#verify_clean certified_from_empty
#verify_clean wrong_pitch_refused
#verify_clean bound_offset_refused
#verify_clean continuation_read
#verify_clean stale_conditional_frame_refused
#verify_clean root_imports_need_reentry

end FormalRV.CompilerExportTests.ScopedLoopExit
