import FormalRV.Compile.Lowering.RecordCompiler.Call.CallEntryContext
import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerCertificate

/-!
# Callee entry state from a caller cursor

This module derives fresh compiler bookkeeping for callee entry from a caller cursor (`empty`, `state`,
`config`, `bases`, `frozen`); the actual active ports and record history are retained. Resource offsets are
evaluated in the caller, so a callee parameter cannot capture the expressions used to compute the four
reservation bases. `windows`, `invariant`, `floors`, `ready` and `tracked` establish the entry invariants.
-/

namespace FormalRV.Compile.CallEntryState

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)

def empty : ScopedSequenceRecords.State := ⟨{}, ScopedRecordContext.empty⟩

def state : RecordContextLowering.State := ⟨empty, .empty⟩

def config (cfg : Config) : Config := { cfg with base := .var "rv_database" }

def bases (cfg : Config) (offset : ProgramRelocation.Offsets)
    (before : ScopedSequenceRecords.State) : CallConvention.Bases :=
  let position := ScopedResourceWindows.position before
  ⟨cfg.base, .add offset.physical position.physical,
    .add offset.logical position.bindings.next, .add offset.syndrome position.syndrome,
    .add offset.record position.record⟩

def frozen (env : Environment) (b : CallConvention.Bases) : ProgramRelocation.Offsets :=
  ⟨.lit (env.eval b.physical), .lit (env.eval b.logical), .lit (env.eval b.syndrome),
    .lit (env.eval b.record)⟩

theorem windows (cfg : Config) (offset : ProgramRelocation.Offsets)
    (before : ScopedSequenceRecords.State) (env inside : Environment) :
    ScopedResourceWindows.bases inside (frozen env (bases cfg offset before))
      (ScopedResourceWindows.position empty) =
      ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before) := by
  simp [ScopedResourceWindows.bases, ScopedResourceWindows.position, ScopedRecursiveContext.entry,
    empty, frozen, bases, Environment.eval, nexpr_eval]

theorem invariant (cfg : Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (env : Environment) (ctx : Instrument.Context) (before : ScopedSequenceRecords.State)
    (cursor : Cursor) (g : PPMGadget) (source : List GExpr) (target : List IdxExpr)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx before cursor)
    (lowered : List.Forall₂ (fun s t ↦ SourceIndex.lower s = some t) source target)
    (fresh : "rv_database" ∉ g.params)
    (free : ∀ row ∈ CallEntryContext.hidden env (bases cfg offset before),
      ∀ e ∈ source, row.1 ∉ e.freeVars []) :
    ScopedSparseReplay.Invariant (config cfg) (frozen env (bases cfg offset before)) above
      (CallConvention.environment env g.params target (bases cfg offset before))
      (CallEntryContext.inside ctx env (bases cfg offset before) g source) empty cursor := by
  refine ⟨?_, ⟨⟨?_, valid.exact.scope.arrays, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, valid.exact.family, valid.exact.data⟩⟩
  · simpa [ScopedSparseReplay.boundary, empty, frozen, bases,
      ScopedResourceWindows.position, ScopedRecursiveContext.entry, Environment.eval, nexpr_eval]
      using! valid.bound
  · exact CallEntryContext.scalars env ctx _ g source target valid.exact.scope.scalars
      valid.exact.scope.arrays lowered free
  · change AffinePlacement.AtBase _
      ((CallConvention.environment env g.params target _).eval (.var "rv_database"))
    rw [CallConvention.data_base env g.params target _ fresh]
    exact CallEntryContext.placement env ctx _ g source valid.exact.scope.placement

theorem floors (cfg : Config) (offset : ProgramRelocation.Offsets)
    (env : Environment) (before : ScopedSequenceRecords.State) (cursor : Cursor)
    (params : List String) (args : List IdxExpr)
    (valid : ScopedResourceContext.Invariant cfg env offset before cursor) :
    ScopedResourceContext.Invariant (config cfg)
      (CallConvention.environment env params args (bases cfg offset before))
      (frozen env (bases cfg offset before)) empty cursor := by
  have same := windows cfg offset before env
    (CallConvention.environment env params args (bases cfg offset before))
  exact ⟨fun pair member ↦ same.symm ▸ valid.recordCeiling pair member,
    fun pair member ↦ same.symm ▸ valid.physicalFloor pair member,
    fun pair member ↦ same.symm ▸ valid.recordFloor pair member,
    fun pair member ↦ same.symm ▸ valid.syndromeFloor pair member, valid.names⟩

theorem ready (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    PlacedAllocation.Ready env offset.logical above state.core.position.bindings := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [state, empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]

theorem tracked (env : Environment) (cursor : Cursor) :
    RecursiveRecordSummary.Tracks env state.records cursor.records :=
  ⟨[], cursor.records, .empty, rfl⟩

#verify_clean windows
#verify_clean invariant
#verify_clean floors
#verify_clean ready
#verify_clean tracked

end FormalRV.Compile.CallEntryState
