import FormalRV.Compile.Lowering.Scoped.ScopedPreparationHistory

/-!
# Scoped cursor context of ports, records and reservations

This module defines the scoped cursor `Invariant`, under which active ports, producer-tagged records and the
reservation cursor advance together (`newPorts`, `written`, `update`, `update_records`, `result_ports`).
Placement is interpreted before preparation binds any source ancilla, and `leaf`, `leaf_scope` and
`leaf_reserved` preserve the invariant through a leaf.
-/

namespace FormalRV.Compile.ScopedCursorContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config Op)
open ScopedPortRelocation (erase move)

def newPorts (state : LocalLowering.State) : Op → List SymbolicPorts.Export
  | .prepare species source => PortPreparation.exports true source state.bindings.next
      (PreparationExecution.arity species)
  | _ => []

theorem written (cfg : Config) (state : LocalLowering.State) (op : Op) :
    ChoiceContext.ports state (ScopedLeafEmission.next cfg state op) = newPorts state op := by
  cases op with
  | prepare species source => exact ChoiceContext.ports_prefix rfl
  | measure target reg index | frame target | rotation spec | conditional band target =>
      simp [ChoiceContext.ports, ScopedLeafEmission.next_bindings, LocalLowering.next,
        CompilerContext.State.write, newPorts]

theorem result_ports (result : ScopedLeafEmission.Result cfg caller position source) (depth : Nat) :
    (result.bindings depth).ports =
      (newPorts (ScopedRecursiveContext.entry caller position) result.op).map (⟨·, depth⟩) ++
        caller.ports := by
  simp only [ScopedLeafEmission.Result.bindings, ScopedRecursiveContext.finish,
    ScopedLeafEmission.Result.after, written]

def update (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (cursor : Cursor) : Cursor :=
  match result.op with
  | .prepare species index => cursor.prepare true species (env.eval index)
  | .measure target reg index => cursor.write true reg (env.eval index)
      (ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded
        (ProgramRelocation.protocol offset above
          (ScopedLeafEmission.protocol cfg (ScopedRecursiveContext.entry caller position) target))))
  | _ => cursor

theorem update_records (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) (cursor : Cursor) :
    (update result offset above env cursor).records =
      ScopedSequenceRecords.leafRecords result offset above env cursor.records := by
  cases shape : result.op <;>
    simp only [update, ScopedSequenceRecords.leafRecords, shape, Cursor.prepare, Cursor.write,
      ↓reduceIte]

structure Invariant (cfg : Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (env : Environment) (ctx : Instrument.Context) (state : ScopedSequenceRecords.State)
    (cursor : Cursor) : Prop where
  scope : FactorCompilation.Scope env ctx cursor cfg.base
    (erase (state.position.bindings.ports.map (move offset.logical above)))
  records : ScopedRecordContext.Tracks env offset.record above state.records cursor.records
  reserved : env.eval offset.logical + env.eval state.position.bindings.next = cursor.reserved
  family : cursor.family = "LogicalAncilla"
  data : cursor.addressing.dataFamily = cfg.dataFamily

theorem leaf_scope (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor)
    (scope : FactorCompilation.Scope env ctx cursor cfg.base
      (erase (caller.ports.map (move offset.logical above))))
    (reserved : env.eval offset.logical + env.eval caller.next = cursor.reserved)
    (fresh : above < depth) :
    FactorCompilation.Scope env ctx (update result offset above env cursor) cfg.base
      (erase ((result.bindings depth).ports.map (move offset.logical above))) := by
  rw [result_ports]
  cases shape : result.op with
  | prepare species index =>
      refine ⟨scope.scalars, scope.arrays, scope.placement, ?_⟩
      simpa only [update, shape, newPorts, ScopedRecursiveContext.entry,
        ScopedPortRelocation.prepare, Cursor.prepare] using!
        ScopedPreparationHistory.placed env cursor offset.logical above depth caller.ports
          scope.ports true true index caller.next species (by simp) fresh reserved
  | measure target reg index | frame target | rotation spec | conditional band target =>
      simp only [newPorts, List.map_nil, List.nil_append, update, shape]
      exact ⟨scope.scalars, scope.arrays, scope.placement, scope.ports⟩

theorem leaf_reserved (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (env : Environment) (cursor : Cursor)
    (reserved : env.eval offset.logical + env.eval caller.next = cursor.reserved) :
    env.eval offset.logical + env.eval (result.bindings depth).next =
      (update result offset above env cursor).reserved := by
  cases shape : result.op <;>
    simp [ScopedLeafEmission.Result.bindings, ScopedRecursiveContext.finish,
      ScopedLeafEmission.Result.after, ScopedLeafEmission.next_bindings, shape, LocalLowering.next,
      CompilerContext.State.prepare, CompilerContext.State.write, ScopedRecursiveContext.entry,
      update, Cursor.prepare, Cursor.write, Environment.eval, nexpr_eval] at reserved ⊢
  all_goals omega

theorem leaf (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position source)
    (valid : Invariant cfg offset above env ctx before cursor) (depth : Nat)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Invariant cfg offset above env ctx (ScopedSequenceRecords.returned depth before result).after
      (update result offset above env cursor) := by
  refine ⟨leaf_scope result offset above depth env ctx cursor valid.scope valid.reserved fresh,
    ?_, leaf_reserved result offset above depth env cursor valid.reserved, ?_, ?_⟩
  · rw [update_records]
    exact ScopedSequenceRecords.leaf_tracked result before.records offset above depth env
      cursor.records valid.records fresh rounds
  · cases shape : result.op <;>
      simpa [update, shape, Cursor.prepare, Cursor.write] using! valid.family
  · cases shape : result.op <;>
      simpa [update, shape, Cursor.prepare, Cursor.write, PreparationExecution.Ports.bind,
        GuardedPreparationCursor.Cursor.ports] using! valid.data

#verify_clean written
#verify_clean result_ports
#verify_clean update_records
#verify_clean leaf_scope
#verify_clean leaf_reserved
#verify_clean leaf

end FormalRV.Compile.ScopedCursorContext
