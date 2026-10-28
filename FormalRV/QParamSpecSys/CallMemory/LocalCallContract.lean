import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory

/-!
# Canonical local storage and memory contract of a call

This module defines `CallContractAssembly.LocalProof`, the canonical local storage and memory contract,
independent of caller assembly, with `SourceServices.localInputs`, `LocalProof.ofStorage`,
`LocalProof.certify` and `LocalProof.certify_eq`. Primitive implementations reuse their proved storage
execution and its bounds. Opaque actions still require their own admission; no parent may replace calls
by flattened operations.
-/
namespace FormalRV.QParamSpecSys
open FormalRV.System.SysProg
set_option autoImplicit false

namespace SourceServices
def localInputs (env : String → Nat) (ops : List SysOp) :=
  CallLifetimeContract.borrowed env (CallLifetimeContract.ordered env ops)
end SourceServices

namespace CallContractAssembly
open SourceServices

structure LocalProof (timing : SysParams) (env : String → Nat) (fields : List (String × Nat))
    (name : String) (start finish : Nat) (ops : List SysOp) (actions : List CallMemory.Action) where
  storage : CallLifetimeContract.Certificate timing env fields name start finish ops
  memory : CallMemory.Certificate timing env actions (localInputs env ops)
  memoryBound : memory.final.peak ≤ storage.budget.qubits
  physicalBound : storage.ledger.peak ≤ memory.final.peak
  returns : (memory.final.outside.live.map Lifetimes.Lease.key).Perm
    (storage.ledger.live.map Lifetimes.Lease.key)

/-- A primitive gadget reuses its lifetime, peak and returned identities without another run. -/
def LocalProof.ofStorage {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops) :
    LocalProof timing env fields name start finish ops (ops.map CallMemory.Action.primitive) where
  storage := storage
  memory := PrimitiveCallMemory.of_storage storage
  memoryBound := storage.peakBound
  physicalBound := Nat.le_refl _
  returns := List.Perm.refl _

/-- The original memory admission and three local obligations, collected in the existing type. -/
def LocalProof.certify {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actions : List CallMemory.Action) :
    Option (LocalProof timing env fields name start finish ops actions) := do
  let memory ← CallMemory.certify timing env actions (localInputs env ops)
  if memoryBound : memory.final.peak ≤ storage.budget.qubits then
    if physicalBound : storage.ledger.peak ≤ memory.final.peak then
      if returns : (memory.final.outside.live.map Lifetimes.Lease.key).Perm
          (storage.ledger.live.map Lifetimes.Lease.key) then
        return ⟨storage, memory, memoryBound, physicalBound, returns⟩
      else none
    else none
  else none

theorem LocalProof.certify_eq {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List CallMemory.Action}
    (proof : LocalProof timing env fields name start finish ops actions) :
    LocalProof.certify proof.storage actions = some proof := by
  rcases proof with ⟨storage, memory, memoryBound, physicalBound, returns⟩
  simp [LocalProof.certify, CallMemory.certify_eq memory, memoryBound, physicalBound, returns]

#verify_clean LocalProof.ofStorage
#verify_clean LocalProof.certify_eq
end CallContractAssembly
end FormalRV.QParamSpecSys
