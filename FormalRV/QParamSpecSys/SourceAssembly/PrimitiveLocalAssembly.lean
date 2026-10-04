import FormalRV.QParamSpecSys.CallMemory.LocalCallContract
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryConverse
import FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly

/-! Assemble a primitive gadget contract from one segmented memory execution.
The existing storage checker discharges the remaining local obligations. Opaque parent memory,
source linkage, service reservations and protocol admission remain separate obligations. -/
namespace FormalRV.QParamSpecSys.CallContractAssembly
open FormalRV.System.SysProg SourceServices
set_option autoImplicit false

/-- Two accepted executions of the same primitive region have exactly the same physical ledger. -/
def LocalProof.withPrimitiveMemory {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive)
      (localInputs env ops)) :
    LocalProof timing env fields name start finish ops (ops.map CallMemory.Action.primitive) := by
  have same : storage.ledger = memory.final.outside :=
    Option.some.inj (storage.lifetime.symm.trans (PrimitiveCallMemory.to_lifetime memory))
  refine ⟨storage, memory, ?_, ?_, ?_⟩
  · rw [PrimitiveCallMemory.peak_eq memory, ← same]
    exact storage.peakBound
  · simpa only [PrimitiveCallMemory.peak_eq memory, same] using
      Nat.le_refl memory.final.outside.peak
  · simpa only [same] using List.Perm.refl (memory.final.outside.live.map Lifetimes.Lease.key)

/-- Reuse the exact primitive execution; check all remaining local contract conditions once. -/
def LocalProof.certifyMemory {timing : SysParams} {env : String → Nat}
    (fields : List (String × Nat)) (name : String) (start finish : Nat) {ops : List SysOp}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive)
      (localInputs env ops)) :
    Option (LocalProof timing env fields name start finish ops
      (ops.map CallMemory.Action.primitive)) := do
  let storage ← CallLifetimeContract.certifyFromRun timing env fields name start finish ops
    memory.final.outside (PrimitiveCallMemory.to_lifetime memory)
  return LocalProof.withPrimitiveMemory storage memory

/-- The assembled result is exactly canonical storage admission followed by local memory admission. -/
theorem LocalProof.certifyMemory_eq {timing : SysParams} {env : String → Nat}
    (fields : List (String × Nat)) (name : String) (start finish : Nat) {ops : List SysOp}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive)
      (localInputs env ops)) :
    LocalProof.certifyMemory fields name start finish memory =
      (CallLifetimeContract.certify timing env fields name start finish ops).bind
        (fun storage ↦ LocalProof.certify storage (ops.map CallMemory.Action.primitive)) := by
  unfold LocalProof.certifyMemory
  rw [CallLifetimeContract.certifyFromRun_eq]
  cases checked : CallLifetimeContract.certify timing env fields name start finish ops with
  | none => rfl
  | some storage =>
      exact (LocalProof.certify_eq (LocalProof.withPrimitiveMemory storage memory)).symm

def LocalProof.fromMemory {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive)
      (localInputs env ops))
    (checked : (LocalProof.certifyMemory fields name start finish memory).isSome = true) :
    LocalProof timing env fields name start finish ops (ops.map CallMemory.Action.primitive) :=
  (LocalProof.certifyMemory fields name start finish memory).get checked

syntax "primitive_local_by_parts" : tactic
macro_rules
  | `(tactic| primitive_local_by_parts) =>
      `(tactic| exact LocalProof.fromMemory (by call_memory_by_parts) (by decide +kernel))

#verify_clean LocalProof.withPrimitiveMemory
#verify_clean LocalProof.certifyMemory
#verify_clean LocalProof.certifyMemory_eq
#verify_clean LocalProof.fromMemory
end FormalRV.QParamSpecSys.CallContractAssembly
