import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext
import FormalRV.Compile.Lowering.Records.CallSubstitution

/-!
# Enclosing allocation state at loop exit

This module constructs the enclosing allocation state by substituting the terminal loop index:
`terminal` is `lower + (upper - lower)`, which also handles reversed and empty intervals, and
`close` substitutes it. `evaluated` and `positions` show the closed state has the bases of the
terminal iteration, and `invariant` carries the sparse invariant at the terminal binding to the
enclosing environment.
-/

namespace FormalRV.Compile.LoopExitPosition

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (Config State bases)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)

def terminal (lo hi : IdxExpr) : IdxExpr := .add lo (.sub hi lo)

def close (binder : String) (lo hi : IdxExpr) (state : State) : State :=
  let substitute := CallSubstitution.index [(binder, terminal lo hi)]
  { bindings :=
      { ports := state.bindings.ports
        records := state.bindings.records
        next := substitute state.bindings.next }
    physical := substitute state.physical
    syndrome := substitute state.syndrome
    record := substitute state.record
    serial := state.serial }

theorem evaluated (env : Environment) (binder : String) (lo hi index : IdxExpr) :
    env.eval (CallSubstitution.index [(binder, terminal lo hi)] index) =
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))).eval
        index := CallSubstitution.index_eval env [(binder, terminal lo hi)] index

theorem positions (env : Environment) (binder : String) (lo hi : IdxExpr) (state : State) :
    bases env (close binder lo hi state) =
      bases (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
        state := by
  simp only [close, bases, evaluated]

theorem invariant (cfg : Config) (env : Environment) (binder : String)
    (lo hi : IdxExpr) (state : State) (cursor : Cursor)
    (unused : LoopBinderContext.free binder state.bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : SparseInvariant cfg
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      (CheckedExecution.sourceContext
        (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))))
      state cursor) :
    SparseInvariant cfg env (CheckedExecution.sourceContext env)
      (close binder lo hi state) cursor := by
  apply LoopBinderContext.leave cfg env binder _ state (close binder lo hi state) cursor
    rfl rfl unused baseFree valid
  rw [positions]
  exact ReservationTraversal.Ordered.refl _

#verify_clean evaluated
#verify_clean positions
#verify_clean invariant

end FormalRV.Compile.LoopExitPosition