import FormalRV.QParamSpecSys.Materialize.QuantumRegisterMap
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Register substitution preserves source expansion and commutes with closed operand and
clock normalization. These symbolic equations allow one placement theorem to cover every call. -/
namespace FormalRV.QParamSpecSys.QuantumRegisterSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem closed (mapping : Reg → Reg) (bindings : Bindings) (op : SysOp) :
    opClosed bindings (QuantumRegisterMap.operation mapping op) = opClosed bindings op := by
  simp [opClosed, opExprs, QuantumRegisterMap.operation, siteExprs,
    QuantumRegisterMap.site, List.flatMap_map, List.map_map, Function.comp_def]

theorem source (mapping : Reg → Reg) {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {epoch : Nat} {body : SysProg} {templates : List SysOp}
    (flat : Lifetimes.flatten body = some templates)
    (bound : templates.all (opClosed (locals ++ globals)) = true) :
    Expands gadgets globals locals active epoch (QuantumRegisterMap.program mapping body)
      ((templates.map (instantiateOp (locals ++ globals) epoch)).map
        (QuantumRegisterMap.operation mapping)) := by
  have mapped : (templates.map (QuantumRegisterMap.operation mapping)).all
      (opClosed (locals ++ globals)) = true := by
    simpa only [List.all_map, Function.comp_def, closed] using bound
  have parsed := PrimitiveInstantiation.source (gadgets := gadgets) (active := active)
    (offset := epoch) (by rw [QuantumRegisterMap.flatten, flat]; rfl) mapped
  simpa only [List.map_map, Function.comp_def, QuantumRegisterMap.instantiate] using parsed

theorem normalize (mapping : Reg → Reg) (env : String → Nat) (op : SysOp) :
    OperandNormalization.operation env (QuantumRegisterMap.operation mapping op) =
      QuantumRegisterMap.operation mapping (OperandNormalization.operation env op) := by
  simp [OperandNormalization.operation, QuantumRegisterMap.operation, RegisterOffset.operation,
    QuantumRegisterMap.site, RegisterOffset.site, List.map_map, Function.comp_def]

theorem clock (mapping : Reg → Reg) (env : String → Nat) (epoch : Nat) (op : SysOp) :
    QuantumRegisterMap.operation mapping (ClockTranslation.operation env epoch op) =
      ClockTranslation.operation env epoch (QuantumRegisterMap.operation mapping op) := rfl

#verify_clean closed
#verify_clean source
#verify_clean normalize
#verify_clean clock
end FormalRV.QParamSpecSys.QuantumRegisterSource
