import FormalRV.QParamSpecSys.CallMemory.BorrowedInputParts
import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! Segmented assembly of the existing physical protocol interpreter. The same routing,
record readiness, decoder and chronology checks run on every instruction. Candidate states
are checked by the shared fold engine; no alternate protocol semantics or unchecked premise
is introduced. Completeness of produced syndrome records remains a separate final check. -/
namespace FormalRV.QParamSpecSys.ProtocolAssembly
open FormalRV.System.SysProg
set_option autoImplicit false

def advance (timing : SysParams) (env : String → Nat)
    (state : Option Protocol.State) (op : SysOp) : Option Protocol.State :=
  state.bind (fun before ↦ Protocol.step timing env before op)

theorem fold_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (state : Option Protocol.State) :
    ops.foldl (advance timing env) state =
      state.bind (Protocol.run timing env ops) := by
  induction ops generalizing state with
  | nil => cases state <;> rfl
  | cons op ops ih =>
      rw [List.foldl_cons, ih]
      cases state <;> simp [advance, Protocol.run]

theorem executed (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before after : Protocol.State)
    (checked : ops.foldl (advance timing env) (some before) = some after) :
    Protocol.run timing env ops before = some after := by
  simpa only [fold_run, Option.bind_some] using checked

/-- A saved run of the canonical physical protocol interpreter from an explicit input state. -/
structure Execution (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) where
  final : Protocol.State
  run : Protocol.run timing env ops before = some final

theorem closed (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (execution : Execution timing env ops (Protocol.initial []))
    (finished : Protocol.complete execution.final = true) :
    Protocol.check timing env [] (Materialize.asProgram ops) = some execution.final := by
  simp only [Protocol.check, List.nodup_nil, decide_true, List.all_nil, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Materialize.flatten_asProgram]
  change (Protocol.run timing env ops (Protocol.initial [])).bind
    (fun final ↦ if Protocol.complete final then some final else none) = some execution.final
  rw [execution.run, Option.bind_some, finished]
  rfl

open Lean Meta Elab Tactic
deriving instance Lean.ToExpr for Protocol.Record
deriving instance Lean.ToExpr for Protocol.Route
deriving instance Lean.ToExpr for Protocol.State

syntax "protocol_run_by_parts" : tactic
elab_rules : tactic
  | `(tactic| protocol_run_by_parts) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Execution 4 do
      throwError "expected ProtocolAssembly.Execution timing env ops before"
    let args := target.getAppArgs
    let timing := args[0]!
    let env := args[1]!
    let ops := args[2]!
    let before := args[3]!
    let timingValue ← unsafe Meta.evalExpr SysParams (mkConst ``SysParams) timing
    let envValue ← unsafe Meta.evalExpr (String → Nat)
      (mkForall `key .default (mkConst ``String) (mkConst ``Nat)) env
    let values ← unsafe Meta.evalExpr (List SysOp) (toTypeExpr (List SysOp)) ops
    let beforeValue ← unsafe Meta.evalExpr Protocol.State (mkConst ``Protocol.State) before
    let step := mkApp2 (mkConst ``advance) timing env
    let (final, folded, value) ← BorrowedInputParts.checkedFold "physical protocol"
      (advance timingValue envValue) step ops values (some beforeValue)
    let some after := value | throwError "physical protocol rejected the trace"
    let afterExpr ← mkAuxDefinitionFor (← mkAuxDeclName `protocol_final) (toExpr after)
    let proof := mkAppN (mkConst ``executed)
      #[timing, env, ops, before, afterExpr, folded]
    -- The checked fold starts at the reflected input and ends at the reflected output.
    -- Both must definitionally equal these exact supplied states; no transport is assumed.
    let expected ← mkAppM ``Option.some #[afterExpr]
    unless ← isDefEq final expected do throwError "protocol final state mismatch"
    goal.assign (mkAppN (mkConst ``Execution.mk) #[timing, env, ops, before, afterExpr, proof])
    replaceMainGoal []

#verify_clean fold_run
#verify_clean executed
#verify_clean closed
end FormalRV.QParamSpecSys.ProtocolAssembly
