import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerIteration

/-!
# Rebinding an allocation counter and a source iterator together

This module rebinds both an allocation counter and a source iterator (`environment`, `context`). Imported
ports and records must be independent of both names (`port_tracks`, `tracks`), while resource positions may
depend on either; `transfer` shows that a single ordered frontier comparison suffices, with no fictitious
intermediate allocation state.
-/

namespace FormalRV.Compile.LoopPairContext

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)
open ScopedLoopBinderContext (free ports records)
open EnvironmentTransport (bind)
open ScopedResourceWindows (bases position)

def environment (env : Environment) (counter binder : String) (i value : Nat) :=
  bind (bind env counter i) binder value

def context (ctx : FormalRV.QParamPPM.Instrument.Context) (counter binder : String)
    (i value : Nat) :=
  LoopSourceContext.bind (LoopSourceContext.bind ctx counter i) binder value

theorem port_tracks (env : Environment) (binder : String) (value : Nat)
    (exports : List SymbolicPorts.Export) (family : String) (active : PortHistory.Map)
    (unused : exports.all (LoopBinderContext.portFree binder) = true) :
    SymbolicPorts.Tracks (bind env binder value) family exports active ↔
      SymbolicPorts.Tracks env family exports active := by
  have restored := EnvironmentTransport.bind_equivalent env binder
    ((env.vars.lookup binder).getD 0) rfl
  exact ⟨fun h ↦ restored.ports.mp (LoopBinderContext.ports env binder value _ _ _ _ unused h),
    fun h ↦ LoopBinderContext.ports env binder _ value _ _ _ unused (restored.ports.mpr h)⟩

theorem tracks (env : Environment) (counter binder : String) (i value : Nat)
    (summary : RecursiveRecordSummary.Summary)
    (counterFree : RecursiveRecordBinderContext.free counter summary = true)
    (binderFree : RecursiveRecordBinderContext.free binder summary = true) :
    RecursiveRecordSummary.Tracks (environment env counter binder i value) summary actual ↔
      RecursiveRecordSummary.Tracks env summary actual :=
  (RecursiveRecordBinderContext.tracks (bind env counter i) binder value summary binderFree).trans
    (RecursiveRecordBinderContext.tracks env counter i summary counterFree)

theorem transfer (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context)
    (counter binder : String) (i j first second : Nat)
    (scalars : LoopSourceContext.Scalars env ctx)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : ports offset above next = ports offset above state)
    (sameRecords : records offset above next = records offset above state)
    (counterFree : free counter offset above state = true)
    (binderFree : free binder offset above state = true)
    (counterBase : IndexScope.absent counter cfg.base = true)
    (binderBase : IndexScope.absent binder cfg.base = true)
    (valid : ScopedSparseReplay.Invariant cfg offset above
      (environment env counter binder i first) (context ctx counter binder i first) state cursor)
    (floors : ScopedResourceContext.Invariant cfg
      (environment env counter binder i first) offset state cursor)
    (ordered : ReservationTraversal.Ordered
      (bases (environment env counter binder i first) offset (position state))
      (bases (environment env counter binder j second) offset (position next))) :
    ScopedSparseReplay.Invariant cfg offset above (environment env counter binder j second)
      (context ctx counter binder j second) next cursor ∧
      ScopedResourceContext.Invariant cfg (environment env counter binder j second)
        offset next cursor := by
  obtain ⟨cp, cr⟩ := Bool.and_eq_true_iff.mp counterFree
  obtain ⟨bp, br⟩ := Bool.and_eq_true_iff.mp binderFree
  refine ⟨⟨valid.bound.trans ordered.2.2.2, ?_⟩, ?_⟩
  · refine ⟨⟨?_, valid.exact.scope.arrays, ?_, ?_⟩, ?_, rfl, valid.exact.family, valid.exact.data⟩
    · exact LoopSourceContext.scalars_bind
        (LoopSourceContext.scalars_bind scalars counter j) binder second
    · simpa only [environment, LoopBinderContext.eval_free _ binder _ cfg.base binderBase,
        LoopBinderContext.eval_free _ counter _ cfg.base counterBase] using!
          valid.exact.scope.placement
    · change SymbolicPorts.Tracks _ cursor.family (ports offset above next)
        cursor.addressing.ancilla
      rw [samePorts]
      exact (port_tracks _ binder second _ _ _ bp).mpr ((port_tracks _ counter j _ _ _ cp).mpr
        ((port_tracks _ counter i _ _ _ cp).mp
          ((port_tracks _ binder first _ _ _ bp).mp valid.exact.scope.ports)))
    · change RecordFamilies.Tracks _ (records offset above next) cursor.records
      rw [sameRecords]
      exact (RecordFamilyBinderContext.tracks _ binder second _ _ br).mpr
        ((RecordFamilyBinderContext.tracks _ counter j _ _ cr).mpr
          ((RecordFamilyBinderContext.tracks _ counter i _ _ cr).mp
            ((RecordFamilyBinderContext.tracks _ binder first _ _ br).mp valid.exact.records)))
  · exact ⟨fun pair member ↦ (floors.recordCeiling pair member).trans ordered.2.1,
      fun pair member ↦ (floors.physicalFloor pair member).trans ordered.1,
      fun pair member ↦ (floors.recordFloor pair member).trans ordered.2.1,
      fun pair member ↦ (floors.syndromeFloor pair member).trans ordered.2.2.1, floors.names⟩

#verify_clean port_tracks
#verify_clean tracks
#verify_clean transfer

end FormalRV.Compile.LoopPairContext
