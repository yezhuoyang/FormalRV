import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.CallMemory.BorrowedExecution

/-! A closed call's existing local proofs establish validity of its canonical public memory
summary. Input/private separation is an explicit premise, never inferred from the peak alone.
The proof does not evaluate the private-identity list or execute either body interpreter. -/
namespace FormalRV.QParamSpecSys.ClosedCallSummaryValidity
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}

theorem borrowed_eq
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops)) :
    (SourceServices.memorySummary storage memory).borrowed = SourceServices.localInputs env ops := rfl

theorem private_eq
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops)) :
    (SourceServices.memorySummary storage memory).privateKeys =
      (ops.flatMap (LifetimeFrame.opened env)).eraseDups := rfl

theorem outputs_eq
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops)) :
    (SourceServices.memorySummary storage memory).outputs =
      CallLifetimeContract.retained (SourceServices.localInputs env ops) storage.ledger := rfl

theorem slots_eq
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops)) :
    (SourceServices.memorySummary storage memory).privateSlots =
      memory.final.peak - (SourceServices.localInputs env ops).length := rfl

theorem outputs_nil
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops))
    (noneReturned : storage.returned = 0) :
    (SourceServices.memorySummary storage memory).outputs = [] := by
  have count := storage.returnedCount.trans noneReturned
  change (CallLifetimeContract.retained (SourceServices.localInputs env ops) storage.ledger).length = 0
    at count
  change CallLifetimeContract.retained (SourceServices.localInputs env ops) storage.ledger = []
  cases returned : CallLifetimeContract.retained (SourceServices.localInputs env ops) storage.ledger with
  | nil => rfl
  | cons head tail => simp [returned] at count

theorem valid {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (SourceServices.localInputs env ops))
    (closed : (SourceServices.memorySummary storage memory).outputs = [])
    (apart : ∀ key ∈ SourceServices.localInputs env ops,
      key ∉ ops.flatMap (LifetimeFrame.opened env)) :
    (SourceServices.memorySummary storage memory).valid = true := by
  change CallLifetimeContract.retained (SourceServices.localInputs env ops) storage.ledger = []
    at closed
  have separate : (SourceServices.localInputs env ops).all (fun key ↦
      !(ops.flatMap (LifetimeFrame.opened env)).eraseDups.contains key) = true := by
    apply List.all_eq_true.mpr
    intro key member
    simpa using apart key member
  have privateUnique : unique ((ops.flatMap (LifetimeFrame.opened env)).eraseDups) = true :=
    decide_eq_true (BorrowedExecution.keys_unique _)
  simp only [SourceServices.memorySummary, CallMemory.Summary.valid, closed,
    decide_eq_true storage.interval, memory.uniqueInputs, privateUnique, separate,
    List.map_nil, show unique [] = true from rfl, List.all_nil,
    List.length_nil, Nat.zero_le, decide_true, Bool.true_and]

#verify_clean borrowed_eq
#verify_clean private_eq
#verify_clean outputs_eq
#verify_clean slots_eq
#verify_clean outputs_nil
#verify_clean valid
end FormalRV.QParamSpecSys.ClosedCallSummaryValidity
