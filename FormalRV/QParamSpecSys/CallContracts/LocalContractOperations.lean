import FormalRV.QParamSpecSys.CallMemory.LocalCallContract
import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Reindex a saved local contract by an exact instruction-list equality. Computational
ledger fields remain direct projections; equality transport affects proofs only. This is
useful when a source layout packages primitives into service groups. -/
namespace FormalRV.QParamSpecSys.LocalContractOperations
open FormalRV.System.SysProg
set_option autoImplicit false

def storage {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {original : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env fields name start finish original)
    (target : List SysOp) (same : original = target) :
    CallLifetimeContract.Certificate timing env fields name start finish target where
  budget := saved.budget
  named := saved.named
  returned := saved.returned
  namedReturn := saved.namedReturn
  ledger := saved.ledger
  lifetime := by rw [← same]; exact saved.lifetime
  inputsUnique := by rw [← same]; exact saved.inputsUnique
  peakBound := saved.peakBound
  interval := saved.interval
  runtimeBound := saved.runtimeBound
  windows := by rw [← same]; exact saved.windows
  inputsPreserved := by rw [← same]; exact saved.inputsPreserved
  returnedCount := by rw [← same]; exact saved.returnedCount
  returnReady := saved.returnReady

def localProof {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {original : List SysOp}
    {actions : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish original actions)
    (target : List SysOp) (same : original = target) :
    CallContractAssembly.LocalProof timing env fields name start finish target actions where
  storage := storage saved.storage target same
  memory := {
    final := saved.memory.final
    executed := by rw [← same]; exact saved.memory.executed
    uniqueInputs := by rw [← same]; exact saved.memory.uniqueInputs
    closed := saved.memory.closed }
  memoryBound := saved.memoryBound
  physicalBound := saved.physicalBound
  returns := saved.returns

theorem ledger_preserved {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {original : List SysOp} {actions : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish original actions)
    (target : List SysOp) (same : original = target) :
    (localProof saved target same).storage.ledger = saved.storage.ledger ∧
      (localProof saved target same).memory.final = saved.memory.final := ⟨rfl, rfl⟩

theorem summary_preserved {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {original : List SysOp} {actions : List CallMemory.Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish original actions)
    (target : List SysOp) (same : original = target) :
    SourceServices.memorySummary (localProof saved target same).storage
      (localProof saved target same).memory = SourceServices.memorySummary saved.storage saved.memory := by
  cases same
  rfl

#verify_clean storage
#verify_clean localProof
#verify_clean ledger_preserved
#verify_clean summary_preserved
end FormalRV.QParamSpecSys.LocalContractOperations
