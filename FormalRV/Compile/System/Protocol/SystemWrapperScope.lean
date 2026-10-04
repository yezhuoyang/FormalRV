import FormalRV.Compile.System.Protocol.SystemPresence
import FormalRV.QParamSpecSys.Instrument.SystemPathReification

/-! Fresh optional wrappers preserve the entire canonical operation, including all
resource and protocol fields. The body need not be a single instruction. This is a
local scope certificate; it does not replace branch admission or source quantum proofs. -/
namespace FormalRV.Compile.SystemWrapperScope
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open Materialize SystemInstrument FormalRV.QParamPPM.Instrument
set_option autoImplicit false

def operationFree (binder : String) (op : SysOp) : Bool :=
  (opExprs op).all (IndexScope.absent binder)

/-- Conservative whole-body test, including unused nested loop declarations. -/
def bodyFree (binder : String) : SysProg → Bool
  | .skip => true
  | .op op => operationFree binder op
  | .seq a b => bodyFree binder a && bodyFree binder b
  | .guard bands body =>
      (bands.flatMap recordExprs).all (IndexScope.absent binder) && bodyFree binder body
  | .forRange name lo hi period body => name != binder &&
      [lo, hi, period.value].all (IndexScope.absent binder) && bodyFree binder body
  | .call _ args start => (start.value :: args).all (IndexScope.absent binder)

def leaves : SysProg → List SysOp
  | .skip | .call _ _ _ => []
  | .op op => [op]
  | .seq a b => leaves a ++ leaves b
  | .guard _ body | .forRange _ _ _ _ body => leaves body

theorem leaves_free (binder : String) (body : SysProg) (fresh : bodyFree binder body = true)
    (op : SysOp) (member : op ∈ leaves body) : operationFree binder op = true := by
  induction body with
  | skip | call => simp [leaves] at member
  | op actual =>
    have equal : op = actual := by simpa [leaves] using member
    subst op
    exact fresh
  | seq a b ia ib =>
    simp only [bodyFree, Bool.and_eq_true] at fresh
    rcases List.mem_append.mp member with left | right
    · exact ia fresh.1 left
    · exact ib fresh.2 right
  | guard bands body ih =>
    simp only [bodyFree, Bool.and_eq_true] at fresh
    exact ih (by tauto) member
  | forRange name lo hi period body ih =>
    simp only [bodyFree, Bool.and_eq_true] at fresh
    exact ih (by tauto) member

theorem substitution (binder : String) (value : IdxExpr) (bindings : List (String × IdxExpr))
    (expr : IdxExpr) (fresh : IndexScope.absent binder expr = true) :
    substIdx ((binder, value) :: bindings) expr = substIdx bindings expr := by
  induction expr with
  | var name =>
    have different : name ≠ binder := by simpa [IndexScope.absent] using fresh
    simp [substIdx, Ne.symm different]
  | lit | add | sub | mul | pow | div | mod | idx | tableMax | ifLt | recBand =>
    simp_all [IndexScope.absent, substIdx]

theorem environment (binder : String) (value : Nat) (bindings : Bindings) :
    envOf ((binder, value) :: bindings) = SystemInstrument.bind (envOf bindings) binder value := by
  funext name
  by_cases same : name = binder
  · subst name
    simp [envOf, SystemInstrument.bind]
  · simp [envOf, SystemInstrument.bind, same, Ne.symm same]

theorem time (binder : String) (value : Nat) (bindings : Bindings) (stamp : Time)
    (fresh : IndexScope.absent binder stamp.value = true) :
    stamp.toNs (envOf ((binder, value) :: bindings)) = stamp.toNs (envOf bindings) := by
  have unchanged := IndexScope.independent binder stamp.value fresh (envOf bindings) [] value
  change stamp.value.eval (SystemInstrument.bind (envOf bindings) binder value) =
    stamp.value.eval (envOf bindings) at unchanged
  rw [environment]
  cases unitEq : stamp.unit <;> simp only [Time.toNs, unitEq, unchanged]

/-- Equality is of the complete canonical SysOp, so no separate resource-field
substitution theorem can accidentally omit workspace, traffic, consumption or duration. -/
theorem instantiated (binder : String) (value offset : Nat) (bindings : Bindings) (op : SysOp)
    (fresh : operationFree binder op = true) :
    instantiateOp ((binder, value) :: bindings) offset op = instantiateOp bindings offset op := by
  have unchanged := SystemPathReification.operation_congr
    (literalBindings ((binder, value) :: bindings)) (literalBindings bindings) op
    (fun expr member ↦ substitution binder (.lit value) (literalBindings bindings) expr
      (List.all_eq_true.mp fresh expr member))
  have clock := time binder value bindings op.startAt
    (List.all_eq_true.mp fresh op.startAt.value (by simp [opExprs]))
  simp only [instantiateOp, unchanged, clock]

/-- Any already proved property of the materialized instruction transports unchanged. -/
theorem transport (property : SysOp → Prop) (binder : String) (value offset : Nat)
    (bindings : Bindings) (op : SysOp) (fresh : operationFree binder op = true)
    (proved : property (instantiateOp bindings offset op)) :
    property (instantiateOp ((binder, value) :: bindings) offset op) := by
  rw [instantiated binder value offset bindings op fresh]
  exact proved

theorem body_instantiated (binder : String) (body : SysProg)
    (fresh : bodyFree binder body = true) (op : SysOp) (member : op ∈ leaves body)
    (value offset : Nat) (bindings : Bindings) :
    instantiateOp ((binder, value) :: bindings) offset op = instantiateOp bindings offset op :=
  instantiated binder value offset bindings op (leaves_free binder body fresh op member)

/-- Predicate-based wrappers have exactly zero or one execution, including all errors
and all quantum outcomes of an arbitrarily complicated nested body. -/
theorem binary_execution {α : Type*} (leaf : Leaf α) (calls : Calls α) (env : Environment)
    (offset : Nat) (binder : String) (enabled : IdxExpr) (period : Time) (body : SysProg)
    (binary : enabled.eval env ≤ 1) (state : State α) :
    run leaf calls env offset (.forRange binder (.lit 0) enabled period body) state =
      if enabled.eval env = 0 then .ok [state]
      else run leaf calls (SystemInstrument.bind env binder 0) offset body state := by
  have same : enabled.eval env = (SystemPresence.present enabled).eval env := by
    rw [SystemPresence.present_eval]
    split <;> omega
  calc
    _ = run leaf calls env offset
        (.forRange binder (.lit 0) (SystemPresence.present enabled) period body) state := by
      simp only [run, nexpr_eval, Nat.sub_zero]
      rw [same]
    _ = _ := SystemPresence.execution leaf calls env offset binder enabled period body state

#verify_clean substitution
#verify_clean leaves_free
#verify_clean environment
#verify_clean time
#verify_clean instantiated
#verify_clean transport
#verify_clean body_instantiated
#verify_clean binary_execution
end FormalRV.Compile.SystemWrapperScope
