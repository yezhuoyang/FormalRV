import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerDescendingExecution
import FormalRV.Compile.Lowering.RecordCompiler.DescendingRecordSummary

/-! Return a descending loop's exact recursive history and active-port effects to its caller.
The full reservation envelope remains separate from the ports active on each execution branch.
The flat record cache is cleared; the existing recursive selector consumes the returned summary. -/
namespace FormalRV.Compile.RecordCompilerDescendingReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State)
open RecordCompilerCertificate (Receipt)
open ScopedResourceWindows (bases position)
open RecordCompilerDescendingExecution (tree ExitBounds)

structure Result (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (hi : IdxExpr) (source : QParamPPMAST) where
  body : RecordCompilerDescending.Result cfg scope offset above depth serial caller gadgets decls
    binder hi source
  history : DescendingRecordSummary.Certificate binder hi
    (RecursiveRecordExtension.since body.entry.records body.body.after.records)

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (hi : IdxExpr) (source : QParamPPMAST)
    (compileBody : (before : State) → Option (Σ output,
      Receipt cfg (⟨binder, .lit 0, hi⟩ :: scope) offset above depth gadgets decls serial
        before source output)) :
    Option (Result cfg scope offset above depth serial caller gadgets decls binder hi source) := do
  let body ← RecordCompilerDescending.lower cfg scope offset above depth serial caller gadgets
    decls binder hi source compileBody
  let history ← DescendingRecordSummary.generate binder hi
    (RecursiveRecordExtension.since body.entry.records body.body.after.records)
  return ⟨body, history.down⟩

def Result.summary (result :
    Result cfg scope offset above depth serial caller gadgets decls binder hi source) :=
  DescendingRecordSummary.summary binder hi
    (RecursiveRecordExtension.since result.body.entry.records result.body.body.after.records)

def core (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (returnDepth : Nat) : ScopedSequenceRecords.State :=
  let allocation := ScopedLoopReservation.close caller.core.position.bindings returnDepth (.lit 0)
    hi result.body.budget.logical.bound.upper result.body.entry.core result.body.body.after.core
  ⟨⟨{ allocation with records := [] },
    { result.body.budget.exit with
      serial := result.body.body.after.core.position.position.serial }⟩,
    ⟨[], rfl⟩⟩

def after
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (returnDepth : Nat) : State :=
  ⟨core result returnDepth, .seq caller.records result.summary⟩

theorem positions
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (returnDepth : Nat) (env : Environment) :
    bases env offset (position (core result returnDepth)) =
      bases env offset result.body.budget.exit := by
  simp only [core, bases, position, ScopedRecursiveContext.entry, ScopedLoopReservation.close,
    ScopedLoopReservation.next, ScopedDescendingBudget.Certificate.exit,
    BoundedDescendingSlot.exit, Environment.eval, nexpr_eval, Nat.sub_zero]

theorem ready
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (returnDepth : Nat) (env : Environment) (fresh : above < returnDepth)
    (valid : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready env offset.logical above (core result returnDepth).position.bindings :=
  let returned := ScopedLoopReservation.ready valid fresh (.lit 0) hi
    result.body.budget.logical.bound.upper result.body.entry.core result.body.body.after.core
  ⟨returned.covered, returned.separated, returned.room⟩

theorem correct
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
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
      (SourceExecution.expand gadgets fuel ctx (.forRangeDown binder sourceHi source))
      (DynamicPreparationMatch.spine (tree result.body.lowered env binder hi)) outputs ∧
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
    RecordCompilerDescendingExecution.histories result.body env ctx sourceHi indexed ready data
      positive rounds held names inputs nonempty valid floors tracked fuel
  have records := result.history.returned env cursors recordSteps
  have ports := ScopedLoopPortHistory.returned
    (fun i ↦ EnvironmentTransport.bind env binder (env.eval hi - 1 - i)) env
    result.body.entry.core result.body.body.after.core offset.logical above returnDepth (.lit 0) hi
    cursors (by simpa only [Environment.eval, nexpr_eval, Nat.sub_zero] using portSteps)
    caller.core.position.bindings.ports
  simp only [Environment.eval, nexpr_eval, Nat.sub_zero] at ports
  rw [origin] at records ports
  obtain ⟨input, inputMember⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have bounds (c : Cursor) (member : c ∈ cursors (env.eval hi)) :
      ExitBounds env (bases env offset result.body.budget.exit) c ∧
        c.family = "LogicalAncilla" ∧ c.addressing.dataFamily = cfg.dataFamily := by
    by_cases zero : env.eval hi = 0
    · rw [zero, origin] at member
      rw [result.body.budget.empty env zero]
      exact ⟨⟨(valid c member).bound, (floors c member).recordCeiling,
        (floors c member).physicalFloor, (floors c member).recordFloor,
        (floors c member).syndromeFloor⟩, (valid c member).exact.family,
        (valid c member).exact.data⟩
    · obtain ⟨last, resources⟩ := finalValid (by omega) c member
      exact ⟨RecordCompilerDescendingExecution.last_bounds result.body env ctx c (by omega)
        last resources, last.exact.family, last.exact.data⟩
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

#verify_clean lower
#verify_clean positions
#verify_clean ready
#verify_clean correct

end FormalRV.Compile.RecordCompilerDescendingReturn
