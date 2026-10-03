import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedSource
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedResources
import FormalRV.QParamSpecSys.NamedOperandTemplate

/-! Bind the actual parsed extraction source family to the saved relocated physical trace.
The gadget shape is checked once. Arbitrary bases and epochs then reuse the generic named
operand theorem, without materializing a new instance or replaying its primitive execution. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25SourceNormalization
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25PrimitiveTemplate
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def quantum : Reg → String
  | .anc => "abase"
  | _ => "dbase"

def classical : CReg → String
  | .syndrome => "cbase"
  | .c => "dbase"

def qDelta (data ancilla : Nat) : Reg → Nat
  | .anc => ancilla
  | _ => data

def cDelta (data syndrome : Nat) : CReg → Nat
  | .syndrome => syndrome
  | .c => data

theorem shape : templates.all (NamedOperandTemplate.operation quantum classical) = true := by
  decide +kernel

theorem gadget (data ancilla syndrome epoch : Nat) :
    (ops data ancilla syndrome epoch).map (OperandNormalization.operation program.env) =
      (Surface25LocalMemory.bodyOps.map
        (RegisterOffset.operation program.env (qDelta data ancilla) (cDelta data syndrome))).map
          (ClockTranslation.operation program.env epoch) := by
  rw [base_exact]
  simp only [ops, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  exact NamedOperandTemplate.operation_normalized quantum classical
    (bindings 0 0 0) (bindings data ancilla syndrome) program.env
    (qDelta data ancilla) (cDelta data syndrome)
    (by intro reg; cases reg <;> rfl) (by intro reg; cases reg <;> rfl)
    (by intro reg; cases reg <;> simp [quantum, qDelta, envOf, bindings])
    (by intro reg; cases reg <;> rfl) (by intro reg; cases reg <;> rfl)
    (by intro reg; cases reg <;> simp [classical, cDelta, envOf, bindings])
    epoch op (List.all_eq_true.mp shape op member)

theorem decoder (i : Nat) :
    OperandNormalization.operation program.env (Surface25RepeatedSource.decodeOp i) =
      ClockTranslation.operation program.env (212175 * i)
        (RegisterOffset.operation program.env (Surface25RepeatedProtocol.quantum i)
          (Surface25RepeatedProtocol.classical i) Surface25Protocol.decoder) := by
  change
    {kind := .decodeSyndrome (.lit 1), qubits := [],
      startAt := ⟨.lit (212175 * i + 202175), .ns⟩,
      reads := [⟨.lit (624 * i), .lit (624 * i + 623), .syndrome⟩]} =
    ({kind := .decodeSyndrome (.lit 1), qubits := [],
      startAt := ⟨.lit (202175 + 212175 * i), .ns⟩,
      reads := [⟨.lit (0 + 624 * i), .lit (623 + 624 * i), .syndrome⟩]} : SysOp)
  simp only [Nat.zero_add, Nat.add_comm]

theorem body (i : Nat) :
    (Surface25RepeatedSource.bodyOps i).map (OperandNormalization.operation program.env) =
      Surface25RepeatedProtocol.body i := by
  have q : qDelta 0 (624 * i) = Surface25RepeatedProtocol.quantum i := by
    funext reg; cases reg <;> rfl
  have c : cDelta 0 (624 * i) = Surface25RepeatedProtocol.classical i := by
    funext reg; cases reg <;> rfl
  unfold Surface25RepeatedSource.bodyOps Surface25RepeatedSource.localOps
  rw [List.map_append, gadget, q, c, List.map_cons, List.map_nil, decoder]
  unfold Surface25RepeatedProtocol.body Surface25ProtocolHistory.scheduledOps
    Surface25RegisterFamily.relocated
  rw [Surface25LocalMemory.partition, List.map_append, List.map_append]
  rfl

theorem iterations (n : Nat) :
    (Surface25RepeatedSource.ops n).map (OperandNormalization.operation program.env) =
      Surface25RepeatedProtocol.operations n := by
  simp only [Surface25RepeatedSource.ops, List.map_flatMap,
    Surface25RepeatedProtocol.operations, body]

#verify_clean shape
#verify_clean gadget
#verify_clean decoder
#verify_clean body
#verify_clean iterations
end FormalRV.Audit.SystemPaperInputs.Surface25SourceNormalization
