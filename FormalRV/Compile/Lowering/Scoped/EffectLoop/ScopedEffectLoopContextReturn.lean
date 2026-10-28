import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopContextHistories
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopRecordReturn
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopPortReturn

/-!
# Escaping contexts of an effect loop

This module derives both escaping contexts from the same accepted body and canonical loop iterations
(`context_exports`, `context_exports_placed`, `context_exports_placed_context`). The record family and the
fixed-size port summary come from exact histories, with caller record and port tracking required only at the
initial cursor list.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (free)
open ScopedLoopIterations (environment context)

theorem context_exports_placed_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (binder : String) (lo hi :
      FormalRV.QEC.Parametric.IdxExpr)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < (env.eval hi - env.eval lo), PlacedAllocation.Ready
      (environment env binder (env.eval lo) i) offset.logical above
      (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (ordered : ∀ i < (env.eval hi - env.eval lo), ReservationTraversal.Ordered
      (bases (environment env binder (env.eval lo) i) offset (position output.after))
      (bases (environment env binder (env.eval lo) (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (LoopSourceContext.iteration ctx binder (env.eval lo) 0) (start gadgets source imports
        initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (exports : List RecordFamilies.Export)
    (tracked : ∀ c ∈ inputs, RecordFamilies.Tracks env exports c.records)
    (returnDepth : Nat) (callerPorts : List ScopedPortRelocation.Export)
    (portsTracked : ∀ c ∈ inputs, SymbolicPorts.Tracks env c.family
      (ScopedPortRelocation.erase (callerPorts.map (ScopedPortRelocation.move offset.logical
        above)))
      c.addressing.ancilla) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ (env.eval hi - env.eval lo), cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder (env.eval lo) i)
          (LoopSourceContext.iteration ctx binder (env.eval lo) i) (start gadgets source imports
            initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder (env.eval lo) i) offset
          (start gadgets source imports initial) c) ∧
      (∀ i < (env.eval hi - env.eval lo), SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder (env.eval lo)
          i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval lo) i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder (env.eval lo) i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder (env.eval lo) i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1))) ∧
      (∀ c ∈ cursors (env.eval hi - env.eval lo), RecordFamilies.Tracks env
        (.loop (ScopedLoopRecordReturn.family binder lo hi offset above depth
          (start gadgets source imports initial) output.after) :: exports) c.records) ∧
      ∀ c ∈ cursors (env.eval hi - env.eval lo), SymbolicPorts.Tracks env c.family
        (ScopedPortRelocation.erase ((ScopedLoopPortReturn.ports returnDepth lo hi
          (start gadgets source imports initial) output.after callerPorts).map
            (ScopedPortRelocation.move offset.logical above))) c.addressing.ancilla := by
  obtain ⟨cursors, origin, invariants, steps⟩ := context_histories_placed_context d env ctx binder
    (env.eval lo)
    (env.eval hi - env.eval lo) offset above unused baseFree ready fresh data
    positive rounds conditions names ordered inputs nonempty valid floors (fuel := fuel)
  refine ⟨cursors, origin, invariants, steps, ?_, ?_⟩
  · exact ScopedLoopRecordReturn.returned d env binder lo hi offset above cursors
      (fun i hi ↦ (steps i hi).2.1) exports (by simpa only [origin] using tracked)
  · exact ScopedLoopPortReturn.returned (environment env binder (env.eval lo)) env
      (start gadgets source imports initial) output.after offset.logical above returnDepth lo hi
      cursors (fun i hi ↦ (steps i hi).2.2) callerPorts (by simpa only [origin] using portsTracked)

theorem context_exports_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < (env.eval hi - env.eval lo), PlacedAllocation.Ready
      (environment env binder (env.eval lo) i) offset.logical above
      (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (ordered : ∀ i < (env.eval hi - env.eval lo), ReservationTraversal.Ordered
      (bases (environment env binder (env.eval lo) i) offset (position output.after))
      (bases (environment env binder (env.eval lo) (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (context env binder (env.eval lo) 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (exports : List RecordFamilies.Export)
    (tracked : ∀ c ∈ inputs, RecordFamilies.Tracks env exports c.records)
    (returnDepth : Nat) (callerPorts : List ScopedPortRelocation.Export)
    (portsTracked : ∀ c ∈ inputs, SymbolicPorts.Tracks env c.family
      (ScopedPortRelocation.erase (callerPorts.map (ScopedPortRelocation.move offset.logical
        above)))
      c.addressing.ancilla) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ (env.eval hi - env.eval lo), cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder (env.eval lo) i)
          (context env binder (env.eval lo) i) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder (env.eval lo) i) offset
          (start gadgets source imports initial) c) ∧
      (∀ i < (env.eval hi - env.eval lo), SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder (env.eval lo) i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval lo) i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder (env.eval lo) i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder (env.eval lo) i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1))) ∧
      (∀ c ∈ cursors (env.eval hi - env.eval lo), RecordFamilies.Tracks env
        (.loop (ScopedLoopRecordReturn.family binder lo hi offset above depth
          (start gadgets source imports initial) output.after) :: exports) c.records) ∧
      ∀ c ∈ cursors (env.eval hi - env.eval lo), SymbolicPorts.Tracks env c.family
        (ScopedPortRelocation.erase ((ScopedLoopPortReturn.ports returnDepth lo hi
          (start gadgets source imports initial) output.after callerPorts).map
            (ScopedPortRelocation.move offset.logical above))) c.addressing.ancilla := by
  exact context_exports_placed_context d env (CheckedExecution.sourceContext env) binder lo hi
    offset above unused baseFree ready fresh data positive rounds conditions names ordered inputs
    nonempty valid floors exports tracked returnDepth callerPorts portsTracked

theorem context_exports (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ∀ i < (env.eval hi - env.eval lo), ScopedAllocationContext.Allocated
        (environment env binder (env.eval lo) i)
      above depth (start gadgets source imports initial).position.bindings)
    (imported : ∀ i < (env.eval hi - env.eval lo), OriginAllocationLedger.Imports
      (environment env binder (env.eval lo) i) above
      offset.logical (start gadgets source imports initial).position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (ordered : ∀ i < (env.eval hi - env.eval lo), ReservationTraversal.Ordered
      (bases (environment env binder (env.eval lo) i) offset (position output.after))
      (bases (environment env binder (env.eval lo) (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (context env binder (env.eval lo) 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (exports : List RecordFamilies.Export)
    (tracked : ∀ c ∈ inputs, RecordFamilies.Tracks env exports c.records)
    (returnDepth : Nat) (callerPorts : List ScopedPortRelocation.Export)
    (portsTracked : ∀ c ∈ inputs, SymbolicPorts.Tracks env c.family
      (ScopedPortRelocation.erase (callerPorts.map (ScopedPortRelocation.move offset.logical
        above)))
      c.addressing.ancilla) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ (env.eval hi - env.eval lo), cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder (env.eval lo) i)
          (context env binder (env.eval lo) i) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder (env.eval lo) i) offset
          (start gadgets source imports initial) c) ∧
      (∀ i < (env.eval hi - env.eval lo), SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder (env.eval lo) i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval lo) i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder (env.eval lo) i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder (env.eval lo) i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1))) ∧
      (∀ c ∈ cursors (env.eval hi - env.eval lo), RecordFamilies.Tracks env
        (.loop (ScopedLoopRecordReturn.family binder lo hi offset above depth
          (start gadgets source imports initial) output.after) :: exports) c.records) ∧
      ∀ c ∈ cursors (env.eval hi - env.eval lo), SymbolicPorts.Tracks env c.family
        (ScopedPortRelocation.erase ((ScopedLoopPortReturn.ports returnDepth lo hi
          (start gadgets source imports initial) output.after callerPorts).map
            (ScopedPortRelocation.move offset.logical above))) c.addressing.ancilla := by
  exact context_exports_placed d env binder lo hi offset above unused baseFree
    (fun i inside ↦ PlacedAllocation.of_scoped (allocated i inside) (imported i inside) fresh)
    fresh data positive rounds conditions names ordered inputs nonempty valid floors exports
    tracked returnDepth callerPorts portsTracked

#verify_clean context_exports_placed_context
#verify_clean context_exports_placed
#verify_clean context_exports

end FormalRV.Compile.ScopedEffectLoopIterations
