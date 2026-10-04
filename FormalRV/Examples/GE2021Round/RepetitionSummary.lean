import FormalRV.Examples.GE2021Round.RepetitionBlocks
import FormalRV.QParamSpecSys.CallContracts.CallSummaryCoordinates

/-! Exact opaque memory summaries of the real calls. The private peak is 629 physical
qubits; the 728 fresh SSA ancilla identities do not imply 728 simultaneously live qubits. -/
namespace FormalRV.Examples.GE2021Round.RepetitionSummary
open FormalRV.System.SysProg QParamSpecSys Lifetimes CallMemory Resource
open RepetitionSource (file callOps)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def inputs := VerifiedResources.dataInputs 729

theorem borrowed_count : LeafInput.borrowed.length = 729 :=
  LeafInput.borrowed_data.length_eq.trans (by simp [VerifiedResources.dataInputs])

theorem borrowed_fixed (i : Nat) : LeafInput.borrowed.map (Repetition.mapping i).qubit =
    LeafInput.borrowed := by
  calc
    _ = LeafInput.borrowed.map id := List.map_congr_left (by
      intro key member
      have input := LeafInput.borrowed_data.mem_iff.mp member
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp input
      rfl)
    _ = _ := List.map_id _

theorem ports (n i : Nat) : SourceServices.localInputs (file n).env (callOps n i) =
    LeafInput.borrowed := by
  rw [IdentityTransport.local_inputs OperandNormalization.identity program.env (file n).env
    (ClosedOperationEnvironment.images program.env (file n).env (callOps n i)
      (RepetitionCall.closed n i)), OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_inputs, RepetitionSource.call_normalized,
    ClockLifetimeContract.local_inputs]
  unfold Repetition.body
  rw [IdentityTransport.local_inputs (Repetition.mapping i) program.env program.env
    (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i)
      LeafInput.leafOps)]
  change (CallLifetimeContract.borrowed program.env
    (CallLifetimeContract.ordered program.env LeafInput.leafOps)).map _ = _
  rw [LeafInput.ordered, LeafInput.borrowed_exact, borrowed_fixed]

def privateKeys (i : Nat) := LeafStorage.privateKeys.map (Repetition.mapping i).qubit

theorem opened (n i : Nat) : ((callOps n i).flatMap
    (LifetimeFrame.opened (file n).env)).eraseDups = privateKeys i := by
  rw [IdentityTransport.private_keys OperandNormalization.identity program.env (file n).env
    (ClosedOperationEnvironment.images program.env (file n).env (callOps n i)
      (RepetitionCall.closed n i)), OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_private, RepetitionSource.call_normalized,
    CallSummaryCoordinates.clock_private]
  unfold Repetition.body
  rw [IdentityTransport.private_keys (Repetition.mapping i) program.env program.env
    (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i)
      LeafInput.leafOps), LeafStorage.opened_exact]
  rfl

def summary (i : Nat) : Summary :=
  ⟨353800 * i, 353800 * i + 353800, LeafInput.borrowed, privateKeys i, 629, []⟩

theorem seed_scope : CallMemoryClosedFamily.Scope inputs LeafStorage.summary := by
  apply ClosedCallerAssembly.full_scope (VerifiedResources.dataInputs_unique 729)
    LeafInput.borrowed_data
  · change unique LeafStorage.privateKeys = true
    have keys : LeafStorage.privateKeys = (List.range 728).map (fun j ↦ (Reg.anc, j)) := by
      decide +kernel
    rw [keys]
    apply decide_eq_true
    exact (List.nodup_range).map (fun _ _ same ↦ (Prod.mk.inj same).2)
  · have ancillas : LeafStorage.privateKeys.all
        (fun key ↦ decide (key.1 = Reg.anc)) = true := by decide +kernel
    intro key member input
    have reg := of_decide_eq_true (List.all_eq_true.mp ancillas key member)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp input
    contradiction
  · decide +kernel
  · rfl

theorem translated (i : Nat) : ClockTranslation.frameSummary (353800 * i)
    (IdentityTransport.frameSummary (Repetition.mapping i) LeafStorage.summary) = summary i := by
  simp only [ClockTranslation.frameSummary, IdentityTransport.frameSummary,
    LeafStorage.summary, borrowed_fixed, borrowed_count, List.map_nil, Nat.zero_add,
    summary, privateKeys, Nat.add_comm]

theorem scope (i : Nat) : CallMemoryClosedFamily.Scope inputs (summary i) := by
  have moved := CallSummaryCoordinates.scope_clock (353800 * i)
    (CallSummaryCoordinates.scope_image (Repetition.mapping i) seed_scope)
  rw [show inputs.map (Repetition.mapping i).qubit = inputs from Repetition.inputs_fixed i,
    translated] at moved
  exact moved

theorem exact (n i : Nat) : SourceServices.memorySummary (RepetitionCall.localProof n i).storage
    (RepetitionCall.localProof n i).memory = summary i := by
  have actual := CallSummaryAssembly.summary_eq (RepetitionCall.localProof n i).storage
    (RepetitionCall.localProof n i).memory LeafInput.borrowed (privateKeys i) 1358 []
    (ports n i) (opened n i) (RepetitionCall.exact_peak n i) (RepetitionCall.private_returns n i)
  simpa only [borrowed_count, summary] using actual

theorem call_actions (n i : Nat) : (RepetitionCall.call n i).actions = [.call (summary i)] := by
  change [Action.call (SourceServices.memorySummary (RepetitionCall.localProof n i).storage
    (RepetitionCall.localProof n i).memory)] = _
  rw [exact]

theorem caller_actions (n : Nat) : (RepetitionBlocks.caller n).actions =
    CallMemoryIterations.actions (CallMemoryClosedFamily.body summary) n ++
      [.primitive (RepetitionSource.decodeOp n)] := by
  change (RepetitionBlocks.calls n).actions ++ _ = _
  rw [RepetitionBlocks.call_actions]
  simp only [call_actions]
  rfl

#verify_clean borrowed_count
#verify_clean borrowed_fixed
#verify_clean ports
#verify_clean opened
#verify_clean seed_scope
#verify_clean translated
#verify_clean scope
#verify_clean exact
#verify_clean call_actions
#verify_clean caller_actions
end FormalRV.Examples.GE2021Round.RepetitionSummary
