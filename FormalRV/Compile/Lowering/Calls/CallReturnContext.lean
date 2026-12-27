import FormalRV.Compile.Lowering.Calls.CallReturn

/-!
# Callee return preserves the joint context invariant

This module proves `preservation`: returning from a callee preserves the joint context invariant, with the
caller's resulting state and cursor given by `state` and `cursor`. The callee supplies its local write history
and local reservation expression, whose execution and syntax induction is separate; the theorem derives the
caller's resulting tracking and reservation rather than assuming them.
-/

namespace FormalRV.Compile.CallReturnContext

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CompilerContext (State Invariant)

def state (before : State) (args : List (String × IdxExpr)) (recordBase used : IdxExpr)
    (ports : List SymbolicPorts.Export) (records : List SymbolicRecordLookup.Entry) : State :=
  { ports := ports.map (CallReturn.port args before.next) ++ before.ports,
    records := records.map (CallReturn.record args recordBase) ++ before.records,
    next := .add before.next (CallSubstitution.index args used) }

def cursor (before : Cursor) (env : Environment) (args : List (String × IdxExpr))
    (recordBase used : IdxExpr) (ports : List PortHistory.Write)
    (records : List (SymbolicRecordLookup.Entry × Bool)) : Cursor :=
  { before with
    reserved := before.reserved + (CallSubstitution.bind env args).eval used
    addressing := { before.addressing with
      ancilla := PortHistory.apply (ports.map (CallReturn.portWrite before.reserved))
        before.addressing.ancilla }
    records := RecordLedger.apply
      ((SymbolicRecordLookup.history (CallSubstitution.bind env args) records).map
        (RecordLedger.shifted (env.eval recordBase))) before.records }

theorem preservation (env : Environment) (ctx : Instrument.Context) (dataBase : IdxExpr)
    (before : State) (active : Cursor) (valid : Invariant env ctx dataBase before active)
    (args : List (String × IdxExpr)) (recordBase used : IdxExpr)
    (ports : List (SymbolicPorts.Export × List PortHistory.Write))
    (records : List (SymbolicRecordLookup.Entry × Bool))
    (represented : ∀ item ∈ ports,
      SymbolicPorts.Represents (CallSubstitution.bind env args) active.family item.1 item.2)
    (known : ∀ item ∈ records, item.1.certain = true → item.2 = true) :
    Invariant env ctx dataBase
      (state before args recordBase used (ports.map Prod.fst) (records.map Prod.fst))
      (cursor active env args recordBase used (SymbolicPorts.history ports) records) := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, ?_⟩, ?_, ?_⟩
  · have tracked := CallReturn.ports env args before.next active.family before.ports
      active.addressing.ancilla valid.scope.ports ports represented
    simpa [state, cursor, List.map_map, Function.comp_def, valid.reserved] using! tracked
  · have tracked := CallReturn.records env args recordBase before.records active
      valid.records records known
    simpa [RecordComposition.Tracks, state, cursor, List.map_map, Function.comp_def]
      using! tracked
  · change env.eval before.next + env.eval (CallSubstitution.index args used) = _
    rw [valid.reserved, CallSubstitution.index_eval]
    rfl

#verify_clean preservation

end FormalRV.Compile.CallReturnContext
