import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopContextReturn
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopExitState
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopSyntax
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedLoopAdmission
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopBudget

/-!
# Caller return state of a retained effect loop

This module proves that accepted common body lowering constructs a complete caller return state for a retained
loop (`exit_correct`, `exit_admitted`, `exit_budgeted`, with the variants `exit_correct_placed`,
`exit_correct_placed_context`, `exit_admitted_context` and `exit_budgeted_context`). Canonical iteration
replay supplies both branch histories, and the endpoint derives the returned contexts, resource floors,
allocation envelope and caller lexical environment.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (free)
open ScopedLoopIterations (environment context)

theorem exit_correct_placed_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (lo hi pitch : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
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
    (caller : ScopedSequenceRecords.State) (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env ctx caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings)
    (offsetFree : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller
      (start gadgets source imports initial) = true) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
          (start gadgets source imports initial) output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env ctx
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c := by
  obtain ⟨cursors, origin, invariants, steps, exported, ports⟩ :=
    context_exports_placed_context d env ctx binder lo hi offset above unused baseFree ready fresh
      data positive rounds conditions names ordered inputs nonempty valid floors
      (ScopedRecordContext.placed offset.record above caller.records)
      (fun c member ↦ (callerValid c member).exact.records) returnDepth
      caller.position.bindings.ports (fun c member ↦ (callerValid c member).exact.scope.ports)
      (fuel := fuel)
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have scope := (callerValid input member).exact.scope
  have replay := ScopedLoopSyntax.source_range_context d env ctx scope.scalars scope.arrays
    offset above binder sourceLo sourceHi lo hi
    loweredLo loweredHi gadgets fuel decls cursors (fun i hi ↦ (steps i hi).1)
  rw [origin] at replay
  refine ⟨cursors (env.eval hi - env.eval lo), replay,
    ScopedLoopExitState.allocated callerAllocated binder lo hi pitch offset depth _ _, ?_⟩
  intro c member
  obtain ⟨valid, floors⟩ := (invariants _ le_rfl).2 c member
  have recordFree : IndexScope.absent binder offset.record = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp offsetFree).1).1).2
  have records := RecordFamilyRebase.tracks_head
    (fun actual ↦ (ScopedLoopFamilyOrigins.relocation env binder lo hi offset above depth
      returnDepth (start gadgets source imports initial) output.after depths recordFree actual).mp)
    (exported c member)
  exact ScopedLoopExitState.leave_context env ctx scope.scalars scope.arrays binder lo hi pitch
    offset above depth returnDepth caller
    (start gadgets source imports initial) output.after c offsetFree layout baseFree valid floors
      (ports c member) records

theorem exit_correct_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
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
    (caller : ScopedSequenceRecords.State) (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings)
    (offsetFree : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller
      (start gadgets source imports initial) = true) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
          (start gadgets source imports initial) output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env (CheckedExecution.sourceContext env)
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c := by
  exact exit_correct_placed_context d env (CheckedExecution.sourceContext env) binder lo hi pitch
    sourceLo sourceHi loweredLo loweredHi offset above unused baseFree ready fresh data positive
    rounds conditions names ordered inputs nonempty valid floors caller returnDepth depths
    callerValid callerAllocated offsetFree layout

theorem exit_correct (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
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
    (caller : ScopedSequenceRecords.State) (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings)
    (offsetFree : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller
      (start gadgets source imports initial) = true) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
          (start gadgets source imports initial) output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env (CheckedExecution.sourceContext env)
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c := by
  exact exit_correct_placed d env binder lo hi pitch sourceLo sourceHi loweredLo loweredHi
    offset above unused baseFree
    (fun i inside ↦ PlacedAllocation.of_scoped (allocated i inside) (imported i inside) fresh)
    fresh data positive rounds conditions names ordered inputs nonempty valid floors caller
    returnDepth depths callerValid callerAllocated offsetFree layout

theorem exit_admitted_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (lo hi pitch : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (initialLogical : IdxExpr)
    (admission : PlacedLoopAdmission.stable binder offset.logical
      (start gadgets source imports initial).position.bindings = true)
    (loFree : IndexScope.absent binder lo = true)
    (initialFree : IndexScope.absent binder initialLogical = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (positioned : SymbolicLoopAffine.normal
        (start gadgets source imports initial).position.bindings.next =
      SymbolicLoopAffine.normal (LoopBodySlots.index binder lo initialLogical pitch))
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above (start gadgets source imports initial).position.bindings)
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
    (caller : ScopedSequenceRecords.State) (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env ctx caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings)
    (offsetFree : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller
      (start gadgets source imports initial) = true) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
          (start gadgets source imports initial) output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env ctx
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c := by
  exact exit_correct_placed_context d env ctx binder lo hi pitch sourceLo sourceHi loweredLo
    loweredHi
    offset above unused baseFree
    (fun i _ ↦ PlacedLoopAdmission.iterations env binder lo offset.logical initialLogical pitch
      above _ admission loFree initialFree pitchFree positioned ready i)
    fresh data positive rounds conditions names ordered inputs nonempty valid floors caller
    returnDepth depths callerValid callerAllocated offsetFree layout

theorem exit_admitted (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (initialLogical : IdxExpr)
    (admission : PlacedLoopAdmission.stable binder offset.logical
      (start gadgets source imports initial).position.bindings = true)
    (loFree : IndexScope.absent binder lo = true)
    (initialFree : IndexScope.absent binder initialLogical = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (positioned : SymbolicLoopAffine.normal
        (start gadgets source imports initial).position.bindings.next =
      SymbolicLoopAffine.normal (LoopBodySlots.index binder lo initialLogical pitch))
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above (start gadgets source imports initial).position.bindings)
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
    (caller : ScopedSequenceRecords.State) (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings)
    (offsetFree : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller
      (start gadgets source imports initial) = true) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
          (start gadgets source imports initial) output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env (CheckedExecution.sourceContext env)
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi pitch offset above depth returnDepth caller
            (start gadgets source imports initial) output.after) c := by
  exact exit_admitted_context d env (CheckedExecution.sourceContext env) binder lo hi pitch
    sourceLo sourceHi loweredLo loweredHi offset above unused baseFree initialLogical admission
    loFree initialFree pitchFree positioned ready fresh data positive rounds conditions names
    ordered inputs nonempty valid floors caller returnDepth depths callerValid callerAllocated
    offsetFree layout

theorem exit_budgeted_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (lo hi : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (offset : ProgramRelocation.Offsets) (above : Nat) (caller : ScopedSequenceRecords.State)
    (budget : ScopedLoopBudget.Certificate binder lo hi offset caller
      (start gadgets source imports initial) output.after)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (admission : PlacedLoopAdmission.stable binder offset.logical
      (start gadgets source imports initial).position.bindings = true)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (LoopSourceContext.iteration ctx binder (env.eval lo) 0) (start gadgets source imports
        initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env ctx caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
          returnDepth caller (start gadgets source imports initial)
          output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env ctx
          (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
            returnDepth caller (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
            returnDepth caller (start gadgets source imports initial) output.after) c := by
  exact exit_admitted_context d env ctx binder lo hi budget.logical.bound.upper sourceLo sourceHi
    loweredLo loweredHi offset above unused baseFree caller.position.bindings.next admission
    budget.logical.lowerFree budget.logical.initialFree budget.logical.bound.upper_free
    budget.logical.layout ready fresh data positive rounds conditions names
    (fun i inside ↦ budget.ordered env i inside) inputs nonempty valid floors caller returnDepth
    depths callerValid callerAllocated budget.offsetFree budget.returnLayout

theorem exit_budgeted (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi : IdxExpr)
    (sourceLo sourceHi : GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (offset : ProgramRelocation.Offsets) (above : Nat) (caller : ScopedSequenceRecords.State)
    (budget : ScopedLoopBudget.Certificate binder lo hi offset caller
      (start gadgets source imports initial) output.after)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (admission : PlacedLoopAdmission.stable binder offset.logical
      (start gadgets source imports initial).position.bindings = true)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (context env binder (env.eval lo) 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs,
      Invariant cfg offset above env (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (ScopedLoopSyntax.tree d env offset above binder lo hi))
      after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
          returnDepth caller (start gadgets source imports initial)
          output.after).position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env (CheckedExecution.sourceContext env)
          (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
            returnDepth caller (start gadgets source imports initial) output.after) c ∧
        ScopedResourceContext.Invariant cfg env offset
          (ScopedLoopExitState.close binder lo hi budget.logical.bound.upper offset above depth
            returnDepth caller (start gadgets source imports initial) output.after) c := by
  exact exit_budgeted_context d env (CheckedExecution.sourceContext env) binder lo hi sourceLo
    sourceHi loweredLo loweredHi offset above caller budget unused baseFree admission ready fresh
    data positive rounds conditions names inputs nonempty valid floors returnDepth depths
    callerValid callerAllocated

#verify_clean exit_correct_placed_context
#verify_clean exit_admitted_context
#verify_clean exit_budgeted_context
#verify_clean exit_budgeted

#verify_clean exit_admitted

#verify_clean exit_correct_placed
#verify_clean exit_correct

end FormalRV.Compile.ScopedEffectLoopIterations
