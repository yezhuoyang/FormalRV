import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly

/-! Infer finite resource permutations, then check the canonical local image relations.
The proposal is untrusted: inconsistent aliases, missing operations, changed work and changed
timing are rejected by the existing relations. No resource interpreter runs during transport.
-/
namespace FormalRV.QParamSpecSys.IdentityInference
open FormalRV.System.SysProg IdentityTransport CallContractAssembly
set_option autoImplicit false

def identity : Renaming := .ofIndices (fun _ i ↦ i) (fun _ i ↦ i)
  (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)

def extendQubit (current : Renaming) (pair : Lifetimes.Key × Lifetimes.Key) : Renaming :=
  let source := current.qubit pair.1
  let target := pair.2
  if source = target then current else
    let swap (reg : Reg) : Nat ≃ Nat :=
      if reg = target.1 then Equiv.swap source.2 target.2 else Equiv.refl Nat
    (Renaming.ofIndices (fun reg i ↦ swap reg i) (fun _ i ↦ i)
      (fun reg ↦ (swap reg).injective) (fun _ _ _ h ↦ h)).comp current

def extendRecord (current : Renaming) (pair : Protocol.RecordKey × Protocol.RecordKey) :
    Renaming :=
  let source := current.classical pair.1
  let target := pair.2
  if source = target then current else
    let swap (reg : CReg) : Nat ≃ Nat :=
      if reg = target.1 then Equiv.swap source.2 target.2 else Equiv.refl Nat
    (Renaming.ofIndices (fun _ i ↦ i) (fun reg i ↦ swap reg i)
      (fun _ _ _ h ↦ h) (fun reg ↦ (swap reg).injective)).comp current

def qubits (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  Lifetimes.keysOf env 1 op.qubits ++ Lifetimes.allocationKeys env op ++
    Lifetimes.releasedKeys env op ++ Lifetimes.workspaceKeys env op

def records (env : String → Nat) (op : SysOp) : List Protocol.RecordKey :=
  Protocol.recordKeys env op.reads ++ Protocol.recordKeys env op.writes

def actionQubits (env : String → Nat) : CallMemory.Action → List Lifetimes.Key
  | .primitive op => qubits env op
  | .call frame => frame.borrowed ++ frame.privateKeys ++ frame.outputs.map Lifetimes.Lease.key

def propose (fromEnv toEnv : String → Nat) (sources targets : List SysOp)
    (sourceActions targetActions : List CallMemory.Action) : Renaming :=
  let quantumPairs := ((sources.flatMap (qubits fromEnv)).zip
    (targets.flatMap (qubits toEnv))) ++
    ((sourceActions.flatMap (actionQubits fromEnv)).zip
      (targetActions.flatMap (actionQubits toEnv)))
  let classicalPairs := (sources.flatMap (records fromEnv)).zip (targets.flatMap (records toEnv))
  classicalPairs.foldl extendRecord (quantumPairs.foldl extendQubit identity)

structure Images (fromEnv toEnv : String → Nat) (sources targets : List SysOp)
    (sourceActions targetActions : List CallMemory.Action) where
  mapping : Renaming
  operations : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets
  actions : List.Forall₂ (ActionImage mapping fromEnv toEnv) sourceActions targetActions

def infer (fromEnv toEnv : String → Nat) (sources targets : List SysOp)
    (sourceActions targetActions : List CallMemory.Action) :
    Option (Images fromEnv toEnv sources targets sourceActions targetActions) :=
  let mapping := propose fromEnv toEnv sources targets sourceActions targetActions
  if operations : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets then
    if actions : List.Forall₂ (ActionImage mapping fromEnv toEnv) sourceActions targetActions then
      some ⟨mapping, operations, actions⟩
    else none
  else none

/-- An inferred image cannot merge distinct resources, including identities outside its sample. -/
theorem Images.no_alias {fromEnv toEnv : String → Nat} {sources targets : List SysOp}
    {sourceActions targetActions : List CallMemory.Action}
    (images : Images fromEnv toEnv sources targets sourceActions targetActions)
    {first second : Lifetimes.Key}
    (equal : images.mapping.qubit first = images.mapping.qubit second) : first = second :=
  images.mapping.qubit_injective equal

/-- Reuse the entire local proof after inference; no target ledger proof is an input. -/
def reuse {timing : SysParams} {fromEnv : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {sources : List SysOp}
    {sourceActions : List CallMemory.Action}
    (source : LocalProof timing fromEnv fields name start finish sources sourceActions)
    (toEnv : String → Nat) (targets : List SysOp) (targetActions : List CallMemory.Action) :
    Option (LocalProof timing toEnv fields name start finish targets targetActions) := do
  let images ← infer fromEnv toEnv sources targets sourceActions targetActions
  return source.rebind images.mapping images.operations images.actions

#verify_clean extendQubit
#verify_clean extendRecord
#verify_clean infer
#verify_clean Images.no_alias
#verify_clean reuse
end FormalRV.QParamSpecSys.IdentityInference
