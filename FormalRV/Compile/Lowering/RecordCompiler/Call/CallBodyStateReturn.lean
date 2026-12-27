import FormalRV.Compile.Lowering.Scoped.Call.ScopedCallReturnState
import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyReturn

/-!
# Caller state after an accepted callee body

This module constructs the caller state after an accepted callee body (`core`, `returned`): it has local
symbolic resource counters, origin-tagged ports, a full reservation envelope and the returned recursive record
summary. `windows`, `boundary`, `floors`, `ports`, `ready` and `histories` prove these components, and
`generate` with `Checked.certifies` packages them as a checked return. The environment-indexed body adapter
remains explicit.
-/

namespace FormalRV.Compile.CallBodyStateReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallBodyConstruction (Result)
open CallBodyReturn (Returning bindings)
open CallEntryState (bases frozen config)

def core (args : List (String × IdxExpr)) (depth : Nat)
    (caller callee : ScopedSequenceRecords.State) : ScopedSequenceRecords.State :=
  ⟨⟨ScopedCallReturnState.close args depth caller.position.bindings callee.position.bindings,
    { physical := .add caller.position.position.physical
        (CallSubstitution.index args callee.position.position.physical)
      syndrome := .add caller.position.position.syndrome
        (CallSubstitution.index args callee.position.position.syndrome)
      record := .add caller.position.position.record
        (CallSubstitution.index args callee.position.position.record)
      serial := caller.position.position.serial }⟩, ScopedRecordContext.empty⟩

theorem core_serial (args : List (String × IdxExpr)) (depth : Nat)
    (caller callee : ScopedSequenceRecords.State) :
    (core args depth caller callee).position.position.serial = caller.position.position.serial :=
  rfl

def returned (r : Returning cfg offset above depth serial env before gadgets decls name args)
    (caller : RecursiveRecordSummary.Summary) : RecordContextLowering.State :=
  ⟨core (bindings r.compiled) depth before r.compiled.output.after.core,
    .seq caller r.returned.summary⟩

theorem windows (r : Result cfg offset above depth serial env before gadgets decls name args) :
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position
      (core (bindings r) depth before r.output.after.core)) =
    ScopedResourceWindows.bases r.environment (frozen env (bases cfg offset before))
      (ScopedResourceWindows.position r.output.after.core) := by
  simp only [ScopedResourceWindows.bases, ScopedResourceWindows.position,
    ScopedRecursiveContext.entry, core, ScopedCallReturnState.close, ScopedCallReturnState.next]
  change (ReservationTraversal.Bases.mk
    (env.eval offset.physical + (env.eval before.position.position.physical +
      env.eval (CallSubstitution.index (bindings r)
        r.output.after.core.position.position.physical)))
    (env.eval offset.record + (env.eval before.position.position.record +
      env.eval (CallSubstitution.index (bindings r) r.output.after.core.position.position.record)))
    (env.eval offset.syndrome + (env.eval before.position.position.syndrome +
      env.eval (CallSubstitution.index (bindings r)
        r.output.after.core.position.position.syndrome)))
    (env.eval offset.logical + (env.eval before.position.bindings.next +
      env.eval (CallSubstitution.index (bindings r)
        r.output.after.core.position.bindings.next)))) = _
  simp only [CallSubstitution.index_eval, CallBodyReturn.bound]
  simp [frozen, bases, ScopedResourceWindows.position, ScopedRecursiveContext.entry,
    Environment.eval, nexpr_eval, Nat.add_assoc]

theorem boundary (r : Result cfg offset above depth serial env before gadgets decls name args) :
    ScopedSparseReplay.boundary env offset (core (bindings r) depth before r.output.after.core) =
    ScopedSparseReplay.boundary r.environment (frozen env (bases cfg offset before))
      r.output.after.core := congrArg ReservationTraversal.Bases.logical (windows r)

theorem floors (r : Result cfg offset above depth serial env before gadgets decls name args)
    (c : Cursor) (valid : ScopedResourceContext.Invariant (config cfg) r.environment
      (frozen env (bases cfg offset before)) r.output.after.core c) :
    ScopedResourceContext.Invariant cfg env offset
      (core (bindings r) depth before r.output.after.core) c := by
  refine ⟨?_, ?_, ?_, ?_, valid.names⟩
  · intro pair member
    rw [windows]
    exact valid.recordCeiling pair member
  · intro pair member
    rw [windows]
    exact valid.physicalFloor pair member
  · intro pair member
    rw [windows]
    exact valid.recordFloor pair member
  · intro pair member
    rw [windows]
    exact valid.syndromeFloor pair member

theorem ports (r : Result cfg offset above depth serial env before gadgets decls name args)
    (fresh : above < depth)
    (localPorts : ScopedCallReturnState.Local above r.output.after.core.position.bindings)
    (family : String) (input output : PortHistory.Map)
    (valid : ScopedPortHistory.Delta r.environment
      (frozen env (bases cfg offset before)).logical above family []
      r.output.after.core.position.bindings.ports input output) :
    ScopedPortHistory.Delta env offset.logical above family before.position.bindings.ports
      (core (bindings r) depth before r.output.after.core).position.bindings.ports
      input output := by
  apply ScopedCallReturnState.history env (bindings r) offset.logical
    (frozen env (bases cfg offset before)).logical above depth above family
    before.position.bindings r.output.after.core.position.bindings input output fresh localPorts
  · rfl
  · simpa only [CallBodyReturn.bound] using! valid

theorem ready (r : Result cfg offset above depth serial env before gadgets decls name args)
    (fresh : above < depth)
    (localPorts : ScopedCallReturnState.Local above r.output.after.core.position.bindings)
    (valid : PlacedAllocation.Ready env offset.logical above before.position.bindings) :
    PlacedAllocation.Ready env offset.logical above
      (core (bindings r) depth before r.output.after.core).position.bindings := by
  have callee := r.body.ready r.environment (CallEntryState.ready r.environment _ above) fresh
  exact ScopedCallReturnState.ready valid ((CallBodyReturn.bound r).symm ▸ callee)
    localPorts fresh

theorem histories
    (r : Returning cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (initialFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) (caller : RecursiveRecordSummary.Summary)
    (localPorts : ScopedCallReturnState.Local above
      r.compiled.output.after.core.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx
        (.call name args (.gen (.var FormalRV.Shor.Program.GateLang.idxVar))))
      (DynamicPreparationMatch.spine (r.compiled.body.tree r.compiled.environment)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx (returned r caller).core
        c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset (returned r caller).core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env caller (returned r caller).records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        (returned r caller).core.position.bindings.ports inputs after := by
  obtain ⟨after, replay, finalValid, finalFloors, extensions, portHistories⟩ :=
    r.compiled.histories ctx inputs nonempty valid initialFloors fresh data positive rounds names
      fuel
  have portReturns : ScopedPortHistory.Branches env offset.logical above
      before.position.bindings.ports (returned r caller).core.position.bindings.ports
      inputs after := by
    intro c member
    obtain ⟨initial, present, sameFamily, history⟩ := portHistories c member
    exact ⟨initial, present, sameFamily, ports r.compiled fresh localPorts _ _ _ history⟩
  refine ⟨after, replay, ?_, ?_, ?_, portReturns⟩
  · intro c member
    obtain ⟨initial, present, sameFamily, history⟩ := portReturns c member
    have scope := (valid initial present).exact.scope
    have inside := finalValid c member
    refine ⟨?_, ⟨⟨scope.scalars, scope.arrays, scope.placement, ?_⟩,
      RecordFamilies.Tracks.empty _ _, rfl, inside.exact.family, inside.exact.data⟩⟩
    · change c.reserved ≤ ScopedSparseReplay.boundary env offset
        (core (bindings r.compiled) depth before r.compiled.output.after.core)
      rw [boundary]
      exact inside.bound
    · change SymbolicPorts.Tracks env c.family _ c.addressing.ancilla
      rw [sameFamily]
      exact ScopedCallReturnState.tracks history scope.ports
  · intro c member
    exact floors r.compiled c (finalFloors c member)
  · intro c member
    obtain ⟨initial, present, extension⟩ := extensions c member
    exact ⟨initial, present,
      r.returned.returned ((CallBodyReturn.bound r.compiled).symm ▸ extension) caller⟩

structure Checked (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above depth serial : Nat) (env : Environment) (before : ScopedSequenceRecords.State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr) where
  result : Returning cfg offset above depth serial env before gadgets decls name args
  localPorts : ScopedCallReturnState.Local above result.compiled.output.after.core.position.bindings

def generate (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above depth serial : Nat) (env : Environment) (before : ScopedSequenceRecords.State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr) :
    Option (Checked cfg offset above depth serial env before gadgets decls name args) := do
  let result ← CallBodyReturn.generate cfg offset above depth serial env before gadgets decls
    name args
  if localPorts : ScopedCallReturnState.Local above
      result.compiled.output.after.core.position.bindings then
    return ⟨result, localPorts⟩
  else none

theorem Checked.certifies
    (r : Checked cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (initialFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (initialReady : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) (caller : RecursiveRecordSummary.Summary)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller c.records) :
    PlacedAllocation.Ready env offset.logical above
      (returned r.result caller).core.position.bindings ∧
    ∃ certificate, SparseReplay.certifyAll cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx
        (.call name args (.gen (.var FormalRV.Shor.Program.GateLang.idxVar))))
      (r.result.compiled.body.tree r.result.compiled.environment) = some certificate ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env ctx
        (returned r.result caller).core c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset
        (returned r.result caller).core c) ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks env
        (returned r.result caller).records c.records) ∧
      ∀ targetGadgets targetFuel, GuardedTargetExecution.expand targetGadgets
        r.result.compiled.body.budget targetFuel
        (CheckedExecution.targetContext r.result.compiled.environment)
        r.result.compiled.output.instructions =
          .ok (r.result.compiled.body.tree r.result.compiled.environment) := by
  obtain ⟨after, replay, finalValid, finalFloors, extensions, _⟩ := histories r.result ctx inputs
    nonempty valid initialFloors fresh data positive rounds names fuel caller r.localPorts
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨ready r.result.compiled fresh r.localPorts initialReady,
    certificate, accepted, ?_, ?_, ?_, ?_⟩
  · exact fun c member ↦ finalValid c (ending ▸ member)
  · exact fun c member ↦ finalFloors c (ending ▸ member)
  · intro c member
    obtain ⟨initial, present, extension⟩ := extensions c (ending ▸ member)
    exact extension.tracks (tracked initial present)
  · exact fun gs fuel ↦ (r.result.compiled.body.decoding _ gs fuel).expands

#verify_clean core_serial
#verify_clean windows
#verify_clean boundary
#verify_clean floors
#verify_clean ports
#verify_clean ready
#verify_clean histories
#verify_clean generate
#verify_clean Checked.certifies

end FormalRV.Compile.CallBodyStateReturn
