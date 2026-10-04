import FormalRV.Examples.GE2021PreparationShared.Input
import FormalRV.Examples.GE2021Round.Input
import FormalRV.QParamSpecSys.Materialize.QuantumRegisterMap

/-! The two helper bodies agree as symbolic source trees, not only at one numeric witness.
All base expressions, ranges, records, opcodes and times remain visible to this comparison. -/
namespace FormalRV.Examples.GE2021PreparationShared.SourcePlacement
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def register : Reg → Reg | .data => .anc | r => r
def dataHelper := (GE2021Round.Resource.program.gadgets.find? (fun g ↦
  g.name == "surfaceRound")).get (by rfl)

theorem formals_exact : Input.ancilla.formals = dataHelper.formals := by rfl

theorem span_exact : Input.ancilla.span = dataHelper.span := by rfl

theorem symbolic_source : Input.ancilla.body =
    QuantumRegisterMap.program register dataHelper.body := by rfl

theorem instantiated (bindings : Materialize.Bindings) (epoch : Nat) :
    (Lifetimes.flatten Input.ancilla.body).map
      (List.map (Materialize.instantiateOp bindings epoch)) =
    (Lifetimes.flatten dataHelper.body).map (fun ops ↦
      (ops.map (Materialize.instantiateOp bindings epoch)).map
        (QuantumRegisterMap.operation register)) := by
  rw [symbolic_source, QuantumRegisterMap.flatten, Option.map_map]
  simp only [List.map_map, Function.comp_def, QuantumRegisterMap.instantiate]

#verify_clean formals_exact
#verify_clean span_exact
#verify_clean symbolic_source
#verify_clean instantiated
end FormalRV.Examples.GE2021PreparationShared.SourcePlacement
