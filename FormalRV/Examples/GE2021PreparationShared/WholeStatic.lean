import FormalRV.Examples.GE2021PreparationShared.PlacementAdmission
import FormalRV.Examples.GE2021PreparationShared.CallerStatic
import FormalRV.Examples.GE2021PreparationShared.WholeWitness

/-! Static physical admission for the whole parsed preparation. Nested loops use
quantified callee facts and address arithmetic; no extraction instance is checked
again, and virtual SSA widths are not confused with physical qubit capacity. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeStatic
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput PreparationProtocol
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev totals := CallerStatic.totals
abbrev check := CallerStatic.check
theorem encoder : operations.all (check env) = true := CallerStatic.encoder

theorem allocation (i : Nat) (legal : i < 92) : check env (AllocationLoop.op i) = true := by
  have bounds : VerifiedResources.withinDeclarations env totals (AllocationLoop.op i) = true := by
    change (((Lifetimes.keysOf env ((AllocationLoop.count i).eval env)
      (AllocationLoop.op i).qubits ++ [] ++ [] ++ []).all
        (RegisterBoundsTransport.quantum env totals)) && true) = true
    simp only [List.append_nil]
    rw [AllocationLoop.keys i legal, Bool.and_true]
    apply List.all_eq_true.mpr
    intro key member
    change key ∈ (List.range (AllocationLoop.size i)).map (fun j ↦ (Reg.anc, i*8+j)) at member
    obtain ⟨j, hj, equal⟩ := List.mem_map.mp member
    subst key
    have member := List.mem_range.mp hj
    change decide (i*8+j < 20385) = true
    apply decide_eq_true
    unfold AllocationLoop.size at member
    omega
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩, bounds⟩, rfl⟩

theorem release : check env FinalRelease.op = true := by decide +kernel

theorem round (globals : Bindings) (batch index : Nat) (legal : batch < 9) (inside : index < 3) :
    (roundOps globals batch index).all (check (envOf globals)) = true := by
  have separate := PreparationLoop.borrowed_private_separate batch index
  have limits := PreparationLoop.within_registers batch index legal inside
  have support := PlacementAdmission.supported globals 0 ((batch*3+index)*728+729)
    ((batch*3+index)*728) (PreparationLoop.epoch batch index)
  have factory := PlacementAdmission.factories globals 0 ((batch*3+index)*728+729)
    ((batch*3+index)*728) (PreparationLoop.epoch batch index) separate
  have bound := PlacementAdmission.bounds globals 0 ((batch*3+index)*728+729)
    ((batch*3+index)*728) (PreparationLoop.epoch batch index) 20385 19656 separate limits.1 limits.2
  have duration := PlacementAdmission.timed globals 0 ((batch*3+index)*728+729)
    ((batch*3+index)*728) (PreparationLoop.epoch batch index)
  apply List.all_eq_true.mpr
  intro op member
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp support op member,
      List.all_eq_true.mp factory op member⟩, List.all_eq_true.mp bound op member⟩,
      List.all_eq_true.mp duration op member⟩

theorem decode (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    check (envOf globals) (decoder globals batch) = true := by
  have bounds : VerifiedResources.withinDeclarations (envOf globals) totals (decoder globals batch) = true := by
    change (Protocol.recordKeys (envOf globals) (decoder globals batch).reads).all
      (fun key ↦ decide (key.2 < (match key.1 with | .c => 0 | .syndrome => 19656))) = true
    rw [decoder_keys globals batch legal]
    apply List.all_eq_true.mpr
    intro key member
    change key ∈ (List.range 2184).map (fun j ↦ (CReg.syndrome, 2184*batch+j)) at member
    obtain ⟨j, hj, equal⟩ := List.mem_map.mp member
    subst key
    have member := List.mem_range.mp hj
    change decide (2184*batch+j < 19656) = true
    apply decide_eq_true
    omega
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩, bounds⟩, rfl⟩

theorem maintenance (globals : Bindings) :
    (PreparationProtocolSource.operations globals).all (check (envOf globals)) = true := by
  apply IterationResources.all_trips
  intro batch legal
  rw [batchOps, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, decode globals batch legal⟩
  apply IterationResources.all_trips
  intro index inside
  exact round globals batch index legal inside

theorem checked : WholeSource.operations.all (check env) = true := by
  have maintained : (PreparationProtocolSource.operations []).all (check env) = true := maintenance []
  rw [WholeSource.operations, List.all_append, List.all_append, List.all_append,
    encoder, maintained, List.all_cons, List.all_nil, release]
  simp only [Bool.and_true]
  apply IterationResources.all_trips
  intro i legal
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using allocation i legal

theorem actual : WholeSource.operations.all (check Input.program.env) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have closed := List.all_eq_true.mp WholeWitness.closed op member
  have saved := List.all_eq_true.mp checked op member
  simp only [check, CallerStatic.check, Bool.and_eq_true] at saved ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ClosedEnvironmentResources.supported env Input.program.env op closed]
    exact saved.1.1.1
  · rw [IdentityTransport.factory_contract _ Input.timing []
      (ClosedOperationEnvironment.image env Input.program.env op closed)]
    exact saved.1.1.2
  · exact RegisterBoundsTransport.image (ClosedOperationEnvironment.image env Input.program.env op closed)
      totals totals (fun _ good ↦ good) (fun _ good ↦ good) saved.1.2
  · rw [ClosedEnvironmentResources.timed env Input.program.env Input.timing op closed]
    exact saved.2

#verify_clean encoder
#verify_clean allocation
#verify_clean release
#verify_clean round
#verify_clean decode
#verify_clean maintenance
#verify_clean checked
#verify_clean actual
end FormalRV.Examples.GE2021PreparationShared.WholeStatic
