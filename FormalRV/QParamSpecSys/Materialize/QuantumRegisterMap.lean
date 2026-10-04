import FormalRV.QParamSpecSys.Materialize.PrimitiveInstantiation

/-! Syntactic quantum-register maps commute with primitive instantiation. This is a source
equation only: a non-injective register map still needs disjoint physical intervals and the
resource-transport proof before it can preserve ownership or admit a caller. -/
namespace FormalRV.QParamSpecSys.QuantumRegisterMap
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def site (mapping : Reg → Reg) (value : Site) : Site := {value with reg := mapping value.reg}

def operation (mapping : Reg → Reg) (op : SysOp) : SysOp :=
  {op with
    qubits := op.qubits.map (site mapping)
    work := op.work.map (site mapping)
    consumes := op.consumes.map (site mapping)}

def program (mapping : Reg → Reg) : SysProg → SysProg
  | .skip => .skip
  | .op op => .op (operation mapping op)
  | .seq a b => .seq (program mapping a) (program mapping b)
  | .forRange binder lo hi period body => .forRange binder lo hi period (program mapping body)
  | .guard controls body => .guard controls (program mapping body)
  | .call name args time => .call name args time

theorem flatten (mapping : Reg → Reg) (body : SysProg) :
    Lifetimes.flatten (program mapping body) =
      (Lifetimes.flatten body).map (List.map (operation mapping)) := by
  induction body with
  | skip => rfl
  | op op => rfl
  | seq a b ia ib =>
    simp only [program, Lifetimes.flatten, ia, ib]
    cases Lifetimes.flatten a <;> cases Lifetimes.flatten b <;> simp [List.map_append]
  | forRange | guard | call => rfl

theorem instantiate (mapping : Reg → Reg) (bindings : Bindings) (epoch : Nat) (op : SysOp) :
    instantiateOp bindings epoch (operation mapping op) =
      operation mapping (instantiateOp bindings epoch op) := by
  simp [instantiateOp, operation, site, substOp, List.map_map, Function.comp_def]

#verify_clean flatten
#verify_clean instantiate
end FormalRV.QParamSpecSys.QuantumRegisterMap
