import FormalRV.QParamSpecSys.CallMemory.IdentityCallContract
import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Reconstruct canonical opaque summaries from transported local contracts. Callers retain
the whole private reservation and returned leases; no inferred zero-workspace summary is used.
-/
namespace FormalRV.QParamSpecSys.IdentityTransport
open FormalRV.System.SysProg SourceServices
set_option autoImplicit false

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

theorem local_inputs {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    localInputs toEnv targets = (localInputs fromEnv sources).map ρ.qubit :=
  borrowed_image ρ fromEnv toEnv (operations_ordered ρ fromEnv toEnv images)

theorem private_keys {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    (targets.flatMap (LifetimeFrame.opened toEnv)).eraseDups =
      ((sources.flatMap (LifetimeFrame.opened fromEnv)).eraseDups).map ρ.qubit := by
  have opened : targets.flatMap (LifetimeFrame.opened toEnv) =
      (sources.flatMap (LifetimeFrame.opened fromEnv)).map ρ.qubit := by
    induction images with
    | nil => rfl
    | cons h tail ih =>
      simp only [List.flatMap_cons, LifetimeFrame.opened, h.allocation, h.work, ih,
        List.map_append]
  rw [opened, qubit_eraseDups]

def localMemory {timing : SysParams} {sources targets : List SysOp}
    {sourceActions targetActions : List CallMemory.Action}
    (ops : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (actions : List.Forall₂ (ActionImage ρ fromEnv toEnv) sourceActions targetActions)
    (source : CallMemory.Certificate timing fromEnv sourceActions (localInputs fromEnv sources)) :
    CallMemory.Certificate timing toEnv targetActions (localInputs toEnv targets) :=
  (local_inputs ρ fromEnv toEnv ops).symm ▸ memoryCertificate ρ fromEnv toEnv actions source

theorem localMemory_final {timing : SysParams} {sources targets : List SysOp}
    {sourceActions targetActions : List CallMemory.Action}
    (ops : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (actions : List.Forall₂ (ActionImage ρ fromEnv toEnv) sourceActions targetActions)
    (source : CallMemory.Certificate timing fromEnv sourceActions (localInputs fromEnv sources)) :
    (localMemory ρ fromEnv toEnv ops actions source).final = frameState ρ source.final := by
  have unchanged {a b : List Lifetimes.Key} (equal : a = b)
      (cert : CallMemory.Certificate timing toEnv targetActions a) :
      (equal ▸ cert).final = cert.final := by cases equal; rfl
  exact unchanged (local_inputs ρ fromEnv toEnv ops).symm
    (memoryCertificate ρ fromEnv toEnv actions source)

/-- Both the local physical ledger and nested private-memory proof are reused in the summary. -/
theorem memorySummary_image {timing : SysParams} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {sources targets : List SysOp}
    {sourceActions targetActions : List CallMemory.Action}
    (ops : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (actions : List.Forall₂ (ActionImage ρ fromEnv toEnv) sourceActions targetActions)
    (storage : CallLifetimeContract.Certificate timing fromEnv fields name start finish sources)
    (source : CallMemory.Certificate timing fromEnv sourceActions (localInputs fromEnv sources)) :
    memorySummary (lifetimeContract ρ fromEnv toEnv ops storage)
      (localMemory ρ fromEnv toEnv ops actions source) =
      frameSummary ρ (memorySummary storage source) := by
  simp only [memorySummary, lifetimeContract, localMemory_final, local_inputs ρ fromEnv toEnv ops,
    private_keys ρ fromEnv toEnv ops, retained_image, List.length_map, frameState, frameSummary]

#verify_clean local_inputs
#verify_clean private_keys
#verify_clean localMemory
#verify_clean localMemory_final
#verify_clean memorySummary_image
end FormalRV.QParamSpecSys.IdentityTransport
