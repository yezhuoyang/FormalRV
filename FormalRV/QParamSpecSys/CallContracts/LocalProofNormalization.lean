import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Reuse an entire local call contract when only operand arithmetic is normalized.
Opaque child summaries are unchanged; both physical and reserved-memory proofs are transported. -/
namespace FormalRV.QParamSpecSys.LocalProofNormalization
open FormalRV.System.SysProg IdentityTransport
set_option autoImplicit false

def action (env : String → Nat) : CallMemory.Action → CallMemory.Action
  | .primitive op => .primitive (OperandNormalization.operation env op)
  | .call summary => .call summary

theorem summary_identity (summary : CallMemory.Summary) :
    frameSummary OperandNormalization.identity summary = summary := by
  have leases : lease OperandNormalization.identity = id := by
    funext value
    cases value
    simp [lease, OperandNormalization.qubit]
  cases summary
  simp only [frameSummary, OperandNormalization.qubit_fn, List.map_id, leases]

theorem actions (env : String → Nat) (items : List CallMemory.Action) :
    List.Forall₂ (ActionImage OperandNormalization.identity env env)
      (items.map (action env)) items := by
  induction items with
  | nil => exact .nil
  | cons item rest ih =>
    apply List.Forall₂.cons _ ih
    cases item with
    | primitive op => exact OperandNormalization.backward env op
    | call summary => exact (summary_identity summary).symm

def proof {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} (ops : List SysOp) (items : List CallMemory.Action)
    (saved : CallContractAssembly.LocalProof timing env fields name start finish
      (ops.map (OperandNormalization.operation env)) (items.map (action env))) :
    CallContractAssembly.LocalProof timing env fields name start finish ops items :=
  saved.rebind OperandNormalization.identity
    (OperandNormalization.images env ops) (actions env items)

theorem summary {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} (ops : List SysOp) (items : List CallMemory.Action)
    (saved : CallContractAssembly.LocalProof timing env fields name start finish
      (ops.map (OperandNormalization.operation env)) (items.map (action env))) :
    SourceServices.memorySummary (proof ops items saved).storage (proof ops items saved).memory =
      SourceServices.memorySummary saved.storage saved.memory := by
  exact (memorySummary_image OperandNormalization.identity env env
    (OperandNormalization.images env ops) (actions env items) saved.storage saved.memory).trans
      (summary_identity _)

/-- Change source-list representations along proved equalities, retaining all saved evidence. -/
def transport {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {items : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish ops items)
    (targets : List SysOp) (actions : List CallMemory.Action)
    (sameOps : targets = ops) (sameActions : actions = items) :
    CallContractAssembly.LocalProof timing env fields name start finish targets actions :=
  sameOps.symm ▸ sameActions.symm ▸ saved

theorem transport_summary {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {items : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish ops items)
    (targets : List SysOp) (actions : List CallMemory.Action)
    (sameOps : targets = ops) (sameActions : actions = items) :
    SourceServices.memorySummary (transport saved targets actions sameOps sameActions).storage
      (transport saved targets actions sameOps sameActions).memory =
      SourceServices.memorySummary saved.storage saved.memory := by
  cases sameOps
  cases sameActions
  rfl

/-- Expose the summary equation through the saved proof API, keeping large implementation
indices abstract during elaboration. -/
theorem rebind_summary {timing : SysParams} {fromEnv toEnv : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops targets : List SysOp} {items actions : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing fromEnv fields name start finish ops items)
    (rho : Renaming) (opImages : List.Forall₂ (OpImage rho fromEnv toEnv) ops targets)
    (actionImages : List.Forall₂ (ActionImage rho fromEnv toEnv) items actions) :
    SourceServices.memorySummary (saved.rebind rho opImages actionImages).storage
      (saved.rebind rho opImages actionImages).memory =
      frameSummary rho (SourceServices.memorySummary saved.storage saved.memory) :=
  memorySummary_image rho fromEnv toEnv opImages actionImages saved.storage saved.memory

/-- Retagging an unchanged named budget does not reopen the implementation summary. -/
theorem withFields_summary {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {items : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish ops items)
    (target : List (String × Nat))
    (budget : AuthoredResourceSpec.readBudget target (name ++ "_") = some saved.storage.budget)
    (returns : CallLifetimeContract.returnCount target name = some saved.storage.returned) :
    SourceServices.memorySummary (saved.withFields target budget returns).storage
      (saved.withFields target budget returns).memory =
      SourceServices.memorySummary saved.storage saved.memory := rfl

#verify_clean summary_identity
#verify_clean actions
#verify_clean proof
#verify_clean summary
#verify_clean transport
#verify_clean transport_summary
#verify_clean rebind_summary
#verify_clean withFields_summary
end FormalRV.QParamSpecSys.LocalProofNormalization
