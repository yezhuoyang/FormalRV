import FormalRV.Examples.GE2021PreparationShared.SourcePlacement
import FormalRV.Examples.GE2021PreparationShared.PlacementBounds
import FormalRV.Examples.GE2021Round.LeafTemplate
import FormalRV.QParamSpecSys.Normalization.QuantumRegisterSource

/-! Bind the actual preparation helper to the saved extraction template for every caller
scope, borrowed/private/syndrome base and entry time. The equation retains all source operands. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementTemplate
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def ops (globals : Bindings) (data ancilla syndrome epoch : Nat) :=
  (LeafTemplate.ops globals data ancilla syndrome epoch).map
    (QuantumRegisterMap.operation SourcePlacement.register)

def relocated (data ancilla syndrome : Nat) :=
  LeafInput.leafOps.map
    (BorrowedAncillaOperations.operation Resource.program.env data ancilla syndrome)

def reference (data ancilla syndrome epoch : Nat) :=
  (relocated data ancilla syndrome).map (ClockTranslation.operation Resource.program.env epoch)

theorem source (globals : Bindings) (data ancilla syndrome epoch : Nat) (active : List String) :
    Expands Input.program.gadgets globals (LeafTemplate.bindings data ancilla syndrome)
      active epoch Input.ancilla.body (ops globals data ancilla syndrome epoch) := by
  rw [SourcePlacement.symbolic_source]
  exact QuantumRegisterSource.source SourcePlacement.register LeafTemplate.flat
    (LeafTemplate.closed globals data ancilla syndrome)

theorem normalized (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).map (OperandNormalization.operation Resource.program.env) =
      reference data ancilla syndrome epoch := by
  calc
    _ = ((LeafTemplate.ops globals data ancilla syndrome epoch).map
        (OperandNormalization.operation Resource.program.env)).map
          (QuantumRegisterMap.operation SourcePlacement.register) := by
      simp only [ops, List.map_map, Function.comp_def, QuantumRegisterSource.normalize]
    _ = _ := by
      rw [LeafTemplate.normalized]
      simp only [reference, relocated, BorrowedAncillaOperations.operation,
        QuantumRegisterImages.operation, List.map_map, Function.comp_def,
        QuantumRegisterSource.clock]
      rfl

theorem operation_count (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).length = 6084 := by
  rw [ops, List.length_map, LeafTemplate.operation_count]

#verify_clean source
#verify_clean normalized
#verify_clean operation_count
end FormalRV.Examples.GE2021PreparationShared.PlacementTemplate
