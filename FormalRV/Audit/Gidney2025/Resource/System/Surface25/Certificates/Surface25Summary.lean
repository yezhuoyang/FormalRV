import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25SourceCall
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25PrivateKeys
import FormalRV.QParamSpecSys.CallSummaryAssembly

/-! Compact opaque-call data, with every field proved equal to the original local summary.
The caller may inspect the 625 borrowed identities and 624 private identities without executing
the callee memory proof or inferring its first-use ports again. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Summary
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def privateKeys := Surface25PrivateKeys.keys

theorem opened : (bodyOps.flatMap (LifetimeFrame.opened program.env)).eraseDups = privateKeys :=
  Surface25PrivateKeys.opened
#verify_clean opened

def summary : CallMemory.Summary :=
  ⟨0, 202175, Surface25BorrowedInputs.inputs, privateKeys, 508, []⟩

theorem exact : SourceServices.memorySummary Surface25LocalContract.storage
    Surface25LocalContract.localProof.memory = summary := by
  have bound := CallSummaryAssembly.summary_eq Surface25LocalContract.storage
    Surface25LocalContract.localProof.memory Surface25BorrowedInputs.inputs privateKeys 1133 []
    Surface25BorrowedInputs.local_inputs opened Surface25LocalContract.exact_peak
    Surface25LocalContract.no_private_returns
  have slots : 1133 - Surface25BorrowedInputs.inputs.length = 508 := by
    rw [Surface25BorrowedInputs.count]
  exact bound.trans (congrArg (fun slots ↦ (⟨0, 202175, Surface25BorrowedInputs.inputs,
    privateKeys, slots, []⟩ : CallMemory.Summary)) slots)
#verify_clean exact

theorem actions : Surface25SourceCall.call.actions = [.call summary] := by
  change [CallMemory.Action.call (SourceServices.memorySummary Surface25LocalContract.storage
    Surface25LocalContract.localProof.memory)] = _
  rw [exact]

def call := CallSummaryAssembly.withActions Surface25SourceCall.call [.call summary] actions

theorem unchanged : call = Surface25SourceCall.call := CallSummaryAssembly.withActions_eq _ _ _

theorem private_count : privateKeys.length = 624 := by rfl

#verify_clean actions
#verify_clean call
#verify_clean unchanged
#verify_clean private_count
end FormalRV.Audit.SystemPaperInputs.Surface25Summary
