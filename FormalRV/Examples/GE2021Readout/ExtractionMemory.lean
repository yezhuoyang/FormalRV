import FormalRV.Examples.GE2021Readout.ExtractionContract
import FormalRV.QParamSpecSys.CallContracts.CallSummaryCoordinates
import FormalRV.QParamSpecSys.CallMemory.WholeAllocationRelease

/-! Canonical opaque extraction memory at arbitrary bases and times. The caller keeps every
resident lease and its historical peak. The 629 private slots are reserved until the full
return and then released; the 729 borrowed data qubits are never counted twice. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionMemory
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round
open CallMemoryClosedFamily Lifetimes
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def mapping (data ancilla : Nat) := RegisterOffset.frameRenaming
  (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta 0)

def borrowed (data ancilla : Nat) := LeafInput.borrowed.map (mapping data ancilla).qubit
def privateKeys (data ancilla : Nat) := LeafStorage.privateKeys.map (mapping data ancilla).qubit
def summary (data ancilla epoch : Nat) : CallMemory.Summary :=
  ⟨epoch, epoch+353800, borrowed data ancilla, privateKeys data ancilla, 629, []⟩

theorem ports (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    SourceServices.localInputs (envOf globals) (ExtractionContract.ops globals data ancilla syndrome
      epoch) = borrowed data ancilla := by
  rw [IdentityTransport.local_inputs OperandNormalization.identity GE2021Round.Resource.program.env
    (envOf globals) (ClosedOperationEnvironment.images _ _ _
      (ExtractionContract.closed globals data ancilla syndrome epoch)),
    OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_inputs GE2021Round.Resource.program.env,
    ExtractionContract.ops, LeafTemplate.normalized, ClockLifetimeContract.local_inputs]
  rw [IdentityTransport.local_inputs
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    GE2021Round.Resource.program.env GE2021Round.Resource.program.env
    (RegisterOffset.images _ _ _ _)]
  change (CallLifetimeContract.borrowed _ (CallLifetimeContract.ordered _ LeafInput.leafOps)).map _ = _
  rw [LeafInput.ordered, LeafInput.borrowed_exact]
  rfl

theorem opened (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    ((ExtractionContract.ops globals data ancilla syndrome epoch).flatMap
      (LifetimeFrame.opened (envOf globals))).eraseDups = privateKeys data ancilla := by
  rw [IdentityTransport.private_keys OperandNormalization.identity GE2021Round.Resource.program.env
    (envOf globals) (ClosedOperationEnvironment.images _ _ _
      (ExtractionContract.closed globals data ancilla syndrome epoch)),
    OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_private GE2021Round.Resource.program.env,
    ExtractionContract.ops, LeafTemplate.normalized, CallSummaryCoordinates.clock_private]
  rw [IdentityTransport.private_keys
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome))
    GE2021Round.Resource.program.env GE2021Round.Resource.program.env
    (RegisterOffset.images _ _ _ _), LeafStorage.opened_exact]
  rfl

theorem borrowed_count (data ancilla : Nat) : (borrowed data ancilla).length = 729 := by
  rw [borrowed, List.length_map, LeafInput.borrowed_data.length_eq]
  simp [VerifiedResources.dataInputs]

/-- This equality binds the compact frame to the actual saved implementation contract. -/
theorem exact_summary (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    SourceServices.memorySummary (ExtractionContract.storage globals data ancilla syndrome epoch)
      (ExtractionContract.localProof globals data ancilla syndrome epoch).memory =
        summary data ancilla epoch := by
  have saved := CallSummaryAssembly.summary_eq
    (ExtractionContract.storage globals data ancilla syndrome epoch)
    (ExtractionContract.localProof globals data ancilla syndrome epoch).memory
    (borrowed data ancilla) (privateKeys data ancilla) 1358 []
    (ports globals data ancilla syndrome epoch) (opened globals data ancilla syndrome epoch)
    (ExtractionContract.storage_peak globals data ancilla syndrome epoch)
    (ExtractionContract.no_private_returns globals data ancilla syndrome epoch)
  simpa only [borrowed_count] using saved

/-- Caller data is the compact proved frame; constructing it never scans the physical body. -/
noncomputable def callBlock (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : FormalRV.QEC.Parametric.IdxExpr) (time : Time)
    (fresh : active.contains "surfaceRound" = false)
    (closed : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true) :=
  CallSummaryAssembly.withActions
    (ExtractionContract.call globals locals active offset data ancilla syndrome time fresh closed)
    [.call (summary (data.eval (envOf (locals ++ globals)))
      (ancilla.eval (envOf (locals ++ globals))) (SourceCompletion.start globals locals offset time))]
    (congrArg (fun value ↦ [CallMemory.Action.call value])
      (exact_summary globals (data.eval (envOf (locals ++ globals)))
        (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
        (SourceCompletion.start globals locals offset time)))

theorem borrowed_region (data ancilla : Nat) {key : Key} (member : key ∈ borrowed data ancilla) :
    key.1 = .data ∧ data ≤ key.2 ∧ key.2 < data+729 := by
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, range, rfl⟩ := List.mem_map.mp (LeafInput.borrowed_data.mem_iff.mp present)
  have bound := List.mem_range.mp range
  change Reg.data = .data ∧ data ≤ i+data ∧ i+data < data+729
  exact ⟨rfl, by omega, by omega⟩

theorem private_ancilla : LeafStorage.privateKeys.all (fun key ↦ key.1 == .anc) = true := by
  decide +kernel

theorem private_unique : LeafStorage.privateKeys.Nodup := by
  exact WholeAllocationRelease.keys_unique LeafStorage.privateKeys (by decide +kernel)

theorem private_region (data ancilla : Nat) {key : Key}
    (member : key ∈ privateKeys data ancilla) : key.1 = .anc ∧ ancilla ≤ key.2 := by
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  have kind : old.1 = .anc := of_decide_eq_true (List.all_eq_true.mp private_ancilla old present)
  change old.1 = .anc ∧ ancilla ≤ old.2+LeafTemplate.qDelta data ancilla old.1
  simp only [kind, LeafTemplate.qDelta]
  exact ⟨True.intro, Nat.le_add_left _ _⟩

theorem valid (data ancilla epoch : Nat) : (summary data ancilla epoch).valid = true := by
  have inputsUnique : (borrowed data ancilla).Nodup :=
    (LeafInput.borrowed_data.nodup_iff.mpr
      (of_decide_eq_true (VerifiedResources.dataInputs_unique 729))).map
        (mapping data ancilla).qubit_injective
  have privateUnique : (privateKeys data ancilla).Nodup := by
    unfold privateKeys
    apply List.Nodup.map (mapping data ancilla).qubit_injective
    exact private_unique
  have apart : (borrowed data ancilla).all (fun key ↦
      !(privateKeys data ancilla).contains key) = true := by
    apply List.all_eq_true.mpr
    intro key member
    have absent : key ∉ privateKeys data ancilla := by
      intro collision
      have impossible := (borrowed_region data ancilla member).1.symm.trans
        (private_region data ancilla collision).1
      cases impossible
    simpa using absent
  simp only [summary, CallMemory.Summary.valid, apart, unique, inputsUnique, privateUnique,
    decide_true, Bool.and_true, List.map_nil, List.all_nil, List.length_nil]
  simp

/-- The caller supplies only its ownership and address separation, not a callee run. -/
theorem scope (inputs : List Key) (data ancilla epoch : Nat)
    (present : borrowed data ancilla ⊆ inputs)
    (earlier : ∀ key ∈ inputs, key.1 = .anc → key.2 < ancilla) :
    Scope inputs (summary data ancilla epoch) := by
  refine ⟨valid data ancilla epoch, present, ?_, rfl⟩
  intro key privateMember inputMember
  have region := private_region data ancilla privateMember
  have limit := earlier key inputMember region.1
  omega

theorem call {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    (globals : Bindings) (data ancilla syndrome epoch id : Nat)
    (before : Closed inputs time bound state)
    (present : borrowed data ancilla ⊆ inputs)
    (earlier : ∀ key ∈ inputs, key.1 = .anc → key.2 < ancilla)
    (later : time ≤ epoch) (room : inputs.length+629 ≤ bound) :
    let actual := SourceServices.memorySummary
      (ExtractionContract.storage globals data ancilla syndrome epoch)
      (ExtractionContract.localProof globals data ancilla syndrome epoch).memory
    CallMemory.run Input.timing (envOf globals) [.enter id actual, .leave id actual] state =
      some (returned state (summary data ancilla epoch)) ∧
    Closed inputs (epoch+353800) bound (returned state (summary data ancilla epoch)) := by
  dsimp only
  rw [exact_summary]
  exact ⟨roundtrip Input.timing (envOf globals) id before (scope inputs data ancilla epoch
      present earlier) later,
    returned_closed before (scope inputs data ancilla epoch present earlier) later room⟩

theorem returned_peak (data ancilla epoch : Nat) (state : CallMemory.State) :
    (returned state (summary data ancilla epoch)).peak =
      max state.peak (state.outside.live.length+629) := rfl

#verify_clean ports
#verify_clean opened
#verify_clean borrowed_count
#verify_clean exact_summary
#verify_clean callBlock
#verify_clean borrowed_region
#verify_clean private_ancilla
#verify_clean private_unique
#verify_clean private_region
#verify_clean valid
#verify_clean scope
#verify_clean call
#verify_clean returned_peak
end FormalRV.Examples.GE2021Readout.ExtractionMemory
