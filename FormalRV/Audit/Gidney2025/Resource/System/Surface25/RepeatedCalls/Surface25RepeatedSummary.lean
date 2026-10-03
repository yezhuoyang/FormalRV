import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedBlocks
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25CallerData
import FormalRV.QParamSpecSys.CallSummaryCoordinates

/-! Compact repeated-call memory summaries, proved equal to the actual source contracts.
Borrowed data identities stay fixed, private SSA identities move by 624 per iteration, and
the private peak remains 508 rather than the 624 virtual ancilla names used over the call. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedSummary
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes CallMemory
open Surface25Completion Surface25RepeatedCall
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem data_fixed (i : Nat) (key : Key) (member : key ∈ Surface25Memory.inputs) :
    (coordinateMap i).qubit key = key := by
  change key ∈ (List.range 625).map (fun j ↦ (Reg.data, j)) at member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem inputs_fixed (i : Nat) : Surface25Memory.inputs.map (coordinateMap i).qubit =
    Surface25Memory.inputs := by
  calc
    _ = Surface25Memory.inputs.map id := List.map_congr_left (fun key member ↦ data_fixed i key member)
    _ = _ := List.map_id _

theorem borrowed_fixed (i : Nat) : Surface25BorrowedInputs.inputs.map (coordinateMap i).qubit =
    Surface25BorrowedInputs.inputs := by
  calc
    _ = Surface25BorrowedInputs.inputs.map id := List.map_congr_left
      (fun key member ↦ data_fixed i key (Surface25BorrowedInputs.input_permutation.mem_iff.mp member))
    _ = _ := List.map_id _

theorem ports (i : Nat) : SourceServices.localInputs program.env (Surface25RepeatedSource.localOps i) =
    Surface25BorrowedInputs.inputs := by
  rw [← CallSummaryCoordinates.normalized_inputs, normalized]
  unfold shifted
  rw [ClockLifetimeContract.local_inputs]
  unfold relocated
  rw [IdentityTransport.local_inputs (coordinateMap i) program.env program.env
    (RegisterOffset.images program.env (Surface25RepeatedProtocol.quantum i)
      (Surface25RepeatedProtocol.classical i) Surface25LocalMemory.bodyOps),
    Surface25BorrowedInputs.local_inputs, borrowed_fixed]

def privateKeys (i : Nat) := Surface25PrivateKeys.keys.map (coordinateMap i).qubit

theorem opened (i : Nat) : ((Surface25RepeatedSource.localOps i).flatMap
    (LifetimeFrame.opened program.env)).eraseDups = privateKeys i := by
  rw [← CallSummaryCoordinates.normalized_private, normalized]
  unfold shifted
  rw [CallSummaryCoordinates.clock_private]
  unfold relocated
  rw [IdentityTransport.private_keys (coordinateMap i) program.env program.env
    (RegisterOffset.images program.env (Surface25RepeatedProtocol.quantum i)
      (Surface25RepeatedProtocol.classical i) Surface25LocalMemory.bodyOps), Surface25PrivateKeys.opened]
  rfl

def summary (i : Nat) : Summary :=
  ⟨212175 * i, 212175 * i + 202175, Surface25BorrowedInputs.inputs, privateKeys i, 508, []⟩

theorem translated (i : Nat) : ClockTranslation.frameSummary (212175 * i)
    (IdentityTransport.frameSummary (coordinateMap i) Surface25CallerData.summary) = summary i := by
  simp only [ClockTranslation.frameSummary, IdentityTransport.frameSummary,
    Surface25CallerData.summary, Surface25CallerData.borrowed_exact, borrowed_fixed,
    List.map_nil, Nat.zero_add, summary, privateKeys, Nat.add_comm]

theorem scope (i : Nat) : CallMemoryClosedFamily.Scope Surface25Memory.inputs (summary i) := by
  have moved := CallSummaryCoordinates.scope_clock (212175 * i)
    (CallSummaryCoordinates.scope_image (coordinateMap i) Surface25CallerData.scope)
  rw [inputs_fixed, translated] at moved
  exact moved

theorem exact (i : Nat) : SourceServices.memorySummary (localProof i).storage (localProof i).memory =
    summary i := by
  have actual := CallSummaryAssembly.summary_eq (localProof i).storage (localProof i).memory
    Surface25BorrowedInputs.inputs (privateKeys i) 1133 [] (ports i) (opened i)
    (Surface25RepeatedCall.exact_peak i) (Surface25RepeatedCall.private_returns i)
  simpa only [Surface25BorrowedInputs.count, summary] using actual

theorem call_actions (i : Nat) : (Surface25RepeatedCall.call i).actions = [.call (summary i)] := by
  change [Action.call (SourceServices.memorySummary (localProof i).storage (localProof i).memory)] = _
  rw [exact]

def actions (i : Nat) : List Action :=
  [.call (summary i), .primitive (Surface25RepeatedSource.decodeOp i)]

theorem body_actions (i : Nat) : (Surface25RepeatedBlocks.body i).actions = actions i := by
  change (Surface25RepeatedCall.call i).actions ++ [.primitive (Surface25RepeatedSource.decodeOp i)] = _
  rw [call_actions]
  rfl

theorem caller_actions (n : Nat) : (Surface25RepeatedBlocks.caller n).actions =
    CallMemoryIterations.actions actions n := by
  rw [Surface25RepeatedBlocks.actions]
  exact congrArg (List.flatMap · (List.range n)) (funext body_actions)

#verify_clean data_fixed
#verify_clean inputs_fixed
#verify_clean borrowed_fixed
#verify_clean ports
#verify_clean opened
#verify_clean translated
#verify_clean scope
#verify_clean exact
#verify_clean call_actions
#verify_clean body_actions
#verify_clean caller_actions
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedSummary
