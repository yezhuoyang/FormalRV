import FormalRV.Examples.GE2021PreparationShared.PlacementContract
import FormalRV.Examples.GE2021PreparationShared.AncillaBoundary
import FormalRV.QParamSpecSys.CallContracts.CallSummaryCoordinates
import FormalRV.QParamSpecSys.CallMemory.WholeAllocationRelease

/-! A compact ownership boundary for every placement of the actual preparation extraction.
The private names and borrowed names may share the ancilla register, but never overlap.
Only this summary is materialized in a caller; its equality to the implementation is proved once. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementMemory
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round
open CallMemoryClosedFamily Lifetimes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def mapping (data ancilla : Nat) := BorrowedAncillaPlacement.key 729 data ancilla
def borrowed (data ancilla : Nat) := LeafInput.borrowed.map (mapping data ancilla)
def privateKeys (data ancilla : Nat) := LeafStorage.privateKeys.map (mapping data ancilla)
def summary (data ancilla epoch : Nat) : CallMemory.Summary :=
  ⟨epoch, epoch + 353800, borrowed data ancilla, privateKeys data ancilla, 629, []⟩

theorem ports (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    SourceServices.localInputs (envOf globals) (PlacementTemplate.ops globals data ancilla syndrome
      epoch) = borrowed data ancilla := by
  rw [IdentityTransport.local_inputs OperandNormalization.identity Resource.program.env
    (envOf globals) (ClosedOperationEnvironment.images _ _ _
      (PlacementContract.closed globals data ancilla syndrome epoch)),
    OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_inputs Resource.program.env,
    PlacementTemplate.normalized, PlacementTemplate.reference, ClockLifetimeContract.local_inputs]
  unfold SourceServices.localInputs PlacementTemplate.relocated
  rw [ResourceTransport.borrowed_image
    (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    Resource.program.env Resource.program.env
    (ResourceTransport.operations_ordered _ _ _ (PlacementBounds.images data ancilla syndrome separate)),
    LeafInput.ordered, LeafInput.borrowed_exact]
  rfl

theorem opened (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    ((PlacementTemplate.ops globals data ancilla syndrome epoch).flatMap
      (LifetimeFrame.opened (envOf globals))).eraseDups = privateKeys data ancilla := by
  rw [IdentityTransport.private_keys OperandNormalization.identity Resource.program.env
    (envOf globals) (ClosedOperationEnvironment.images _ _ _
      (PlacementContract.closed globals data ancilla syndrome epoch)),
    OperandNormalization.qubit_fn, List.map_id]
  rw [← CallSummaryCoordinates.normalized_private Resource.program.env,
    PlacementTemplate.normalized, PlacementTemplate.reference, CallSummaryCoordinates.clock_private]
  unfold PlacementTemplate.relocated
  rw [ResourceTransport.private_keys
    (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    Resource.program.env Resource.program.env (PlacementBounds.images data ancilla syndrome separate),
    LeafStorage.opened_exact]
  rfl

theorem borrowed_count (data ancilla : Nat) : (borrowed data ancilla).length = 729 := by
  rw [borrowed, List.length_map, LeafInput.borrowed_data.length_eq]
  simp [VerifiedResources.dataInputs]

theorem exact_summary (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    SourceServices.memorySummary (PlacementContract.storage globals data ancilla syndrome epoch separate)
      (PlacementContract.localProof globals data ancilla syndrome epoch separate).memory =
        summary data ancilla epoch := by
  have saved := CallSummaryAssembly.summary_eq
    (PlacementContract.storage globals data ancilla syndrome epoch separate)
    (PlacementContract.localProof globals data ancilla syndrome epoch separate).memory
    (borrowed data ancilla) (privateKeys data ancilla) 1358 []
    (ports globals data ancilla syndrome epoch separate) (opened globals data ancilla syndrome epoch separate)
    (PlacementContract.peak globals data ancilla syndrome epoch separate)
    (PlacementContract.no_private_returns globals data ancilla syndrome epoch separate)
  simpa only [borrowed_count] using saved

/-- The caller's data contains one compact call action, not the extraction's operations. -/
noncomputable def callBlock (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : FormalRV.QEC.Parametric.IdxExpr) (time : Time)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false)
    (closed : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (separate : data.eval (envOf (locals ++ globals)) + 729 ≤ ancilla.eval (envOf (locals ++ globals))) :=
  CallSummaryAssembly.withActions
    (PlacementContract.call globals locals active offset data ancilla syndrome time fresh closed separate)
    [.call (summary (data.eval (envOf (locals ++ globals)))
      (ancilla.eval (envOf (locals ++ globals))) (SourceCompletion.start globals locals offset time))]
    (congrArg (fun value ↦ [CallMemory.Action.call value])
      (exact_summary globals (data.eval (envOf (locals ++ globals)))
        (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
        (SourceCompletion.start globals locals offset time) separate))

theorem borrowed_range (data ancilla : Nat) :
    (borrowed data ancilla).Perm ((List.range 729).map (fun i ↦ (Reg.anc, data + i))) := by
  have transported := LeafInput.borrowed_data.map (mapping data ancilla)
  apply transported.trans
  apply List.Perm.of_eq
  simp only [VerifiedResources.dataInputs, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i member
  exact BorrowedAncillaPlacement.borrowed _ _ _ _ (List.mem_range.mp member)

theorem private_range (data ancilla : Nat) :
    privateKeys data ancilla = (List.range 728).map (fun i ↦ (Reg.anc, ancilla + i)) := by
  change ((List.range 728).map (fun i ↦ (Reg.anc, i))).map _ = _
  simp only [List.map_map, Function.comp_def, mapping, BorrowedAncillaPlacement.workspace]

def declaration (data ancilla syndrome : Nat) :=
  AncillaBoundary.declaration.instantiate (envOf (LeafTemplate.bindings data ancilla syndrome))

/-- Match the human-readable interface, instantiated in the actual callee parameter scope. -/
theorem public_memory (env : String → Nat) (data ancilla syndrome epoch : Nat) :
    GadgetInterfaceSpec.Matches (declaration data ancilla syndrome) env (summary data ancilla epoch) := by
  constructor
  · change (keysOf env 1 [⟨.anc, .lit data, some (.lit (data + 728)), none⟩]).Perm _
    simp only [keysOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, siteKeys, siteKeysAt]
    change ((List.range (data + 728 + 1 - data)).map (fun i ↦ (Reg.anc, data + i))).Perm _
    have count : data + 728 + 1 - data = 729 := by omega
    rw [count]
    exact (borrowed_range data ancilla).symm
  · change (keysOf env 1 [⟨.anc, .lit ancilla, some (.lit (ancilla + 727)), none⟩]).Perm _
    simp only [keysOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, siteKeys, siteKeysAt]
    change ((List.range (ancilla + 727 + 1 - ancilla)).map
      (fun i ↦ (Reg.anc, ancilla + i))).Perm _
    have count : ancilla + 727 + 1 - ancilla = 728 := by omega
    rw [count]
    exact List.Perm.of_eq (private_range data ancilla).symm
  · exact List.Perm.refl []
  · rfl

theorem valid (data ancilla epoch : Nat) (separate : data + 729 ≤ ancilla) :
    (summary data ancilla epoch).valid = true := by
  have inputsUnique : (borrowed data ancilla).Nodup :=
    (borrowed_range data ancilla).nodup_iff.mpr
      (List.nodup_range.map (by intro i j h; exact Nat.add_left_cancel (congrArg Prod.snd h)))
  have privateUnique : (privateKeys data ancilla).Nodup := by
    rw [private_range]
    exact List.nodup_range.map (by intro i j h; exact Nat.add_left_cancel (congrArg Prod.snd h))
  have apart : (borrowed data ancilla).all (fun key ↦ !(privateKeys data ancilla).contains key) = true := by
    apply List.all_eq_true.mpr
    intro key member
    have absent : key ∉ privateKeys data ancilla := by
      intro collision
      obtain ⟨i, irange, hi⟩ := List.mem_map.mp ((borrowed_range data ancilla).mem_iff.mp member)
      rw [private_range] at collision
      obtain ⟨j, jrange, hj⟩ := List.mem_map.mp collision
      have equal := congrArg Prod.snd (hi.trans hj.symm)
      have ibound := List.mem_range.mp irange
      omega
    simpa using absent
  simp only [summary, CallMemory.Summary.valid, apart, unique, inputsUnique, privateUnique,
    decide_true, Bool.and_true, List.map_nil, List.all_nil, List.length_nil]
  simp

theorem scope (inputs : List Key) (data ancilla epoch : Nat) (separate : data + 729 ≤ ancilla)
    (present : borrowed data ancilla ⊆ inputs)
    (earlier : ∀ key ∈ inputs, key.1 = .anc → key.2 < ancilla) :
    Scope inputs (summary data ancilla epoch) := by
  refine ⟨valid data ancilla epoch separate, present, ?_, rfl⟩
  intro key privateMember inputMember
  change key ∈ privateKeys data ancilla at privateMember
  rw [private_range] at privateMember
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp privateMember
  have limit := earlier _ inputMember rfl
  omega

theorem call {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    (globals : Bindings) (data ancilla syndrome epoch id : Nat) (separate : data + 729 ≤ ancilla)
    (before : Closed inputs time bound state)
    (present : borrowed data ancilla ⊆ inputs)
    (earlier : ∀ key ∈ inputs, key.1 = .anc → key.2 < ancilla)
    (later : time ≤ epoch) (room : inputs.length + 629 ≤ bound) :
    let actual := SourceServices.memorySummary
      (PlacementContract.storage globals data ancilla syndrome epoch separate)
      (PlacementContract.localProof globals data ancilla syndrome epoch separate).memory
    CallMemory.run Input.timing (envOf globals) [.enter id actual, .leave id actual] state =
      some (returned state (summary data ancilla epoch)) ∧
    Closed inputs (epoch + 353800) bound (returned state (summary data ancilla epoch)) := by
  dsimp only
  rw [exact_summary]
  exact ⟨roundtrip Input.timing (envOf globals) id before (scope inputs data ancilla epoch separate
      present earlier) later,
    returned_closed before (scope inputs data ancilla epoch separate present earlier) later room⟩

#verify_clean ports
#verify_clean opened
#verify_clean borrowed_count
#verify_clean exact_summary
#verify_clean callBlock
#verify_clean borrowed_range
#verify_clean private_range
#verify_clean public_memory
#verify_clean valid
#verify_clean scope
#verify_clean call
end FormalRV.Examples.GE2021PreparationShared.PlacementMemory
