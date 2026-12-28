import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-!
# Attaching a proved memory peak to the source certificate

This module attaches an already proved memory peak to the canonical source certificate (`ofPeak`,
with `copyMemoryActions` and `copyMemoryActions_final`). Arithmetic is proved on an explicit natural
number before specializing to a large closed caller; the same memory execution, declarations, source
layout and service admission are kept.
-/
namespace FormalRV.QParamSpecSys.SourceAdmissionAssembly
open FormalRV.System.SysProg FormalRV.QParamSys.Parser MachineContract
set_option autoImplicit false

/-- Reindex the execution proof while retaining the memory data by direct projection. -/
def copyMemoryActions {timing : SysParams} {env : String → Nat}
    {original : List CallMemory.Action} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env original inputs)
    (actions : List CallMemory.Action) (same : original = actions) :
    CallMemory.Certificate timing env actions inputs where
  final := memory.final
  executed := by rw [← same]; exact memory.executed
  uniqueInputs := memory.uniqueInputs
  closed := memory.closed

theorem copyMemoryActions_final {timing : SysParams} {env : String → Nat}
    {original : List CallMemory.Action} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env original inputs)
    (actions : List CallMemory.Action) (same : original = actions) :
    (copyMemoryActions memory actions same).final = memory.final := rfl

def ofPeak (timing : SysParams) (extra : Axis → SysOp → Nat)
    (fields : List (String × Nat)) (supply : Supply) (file : SysFile)
    (block : SourceServices.Block timing file.gadgets file.witness fields extra [] [] 0 file.body)
    (declarations : Materialize.declarationsOK file.witness file.gadgets = true)
    (accepted : ReservationAdmission.fits block.groups (capacity supply) = true)
    (totals : Totals) (totalsBound : file.totals = some totals)
    (totalsClosed : Materialize.exprClosed file.witness totals.data = true)
    (budget : AuthoredResourceSpec.Budget)
    (budgetBound : AuthoredResourceSpec.readBudget fields = some budget)
    (memory : CallMemory.Certificate timing file.env block.actions
      (VerifiedResources.dataInputs (totals.data.eval file.env)))
    (peak : Nat) (memoryPeak : memory.final.peak = peak)
    (capacityBound : peak ≤ supply.qubits) (budgetRoom : peak ≤ budget.qubits) :
    SourceServices.Certificate timing extra fields supply file where
  block := block
  declarations := declarations
  source := block.layout.expands
  accepted := accepted
  totals := totals
  totalsBound := totalsBound
  totalsClosed := totalsClosed
  budget := budget
  budgetBound := budgetBound
  memory := memory
  memoryCapacity := memoryPeak.le.trans capacityBound
  memoryBudget := memoryPeak.le.trans budgetRoom

#verify_clean copyMemoryActions
#verify_clean copyMemoryActions_final
#verify_clean ofPeak
end FormalRV.QParamSpecSys.SourceAdmissionAssembly
