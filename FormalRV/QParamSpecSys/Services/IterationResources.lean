import FormalRV.QParamSpecSys.Composition.ExecutionIterations
import FormalRV.QParamSpecSys.Services.GadgetServiceComposition
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Symbolic iteration admission into the existing resource certificate. One indexed callee proof
supplies execution, returned boundary states, and a complete service reservation. The caller proves
reservation ordering and capacities, without evaluating an expanded machine-service checker.
This rule permits nested certified bodies; it does not infer a source expansion or call ownership.
-/
namespace FormalRV.QParamSpecSys.IterationResources
open FormalRV.System.SysProg GadgetServices MachineContract
set_option autoImplicit false

theorem ordered_groups {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (group : Nat → CertifiedGroup timing env extra) (n : Nat)
    (ordered : ∀ i j, i < j → j < n →
      (group i).reservation.finishNs ≤ (group j).reservation.startNs) :
    ((List.range n).map group).Pairwise
      (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih (fun i j h hj ↦ ordered i j h (Nat.lt_succ_of_lt hj)), by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst b
    exact ordered i n (List.mem_range.mp hi) (Nat.lt_succ_self n)

theorem all_trips (body : Nat → List SysOp) (n : Nat) (p : SysOp → Bool)
    (perTrip : ∀ i, i < n → (body i).all p = true) :
    ((List.range n).flatMap body).all p = true := by
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_range] at *
  intro op ⟨i, member, present⟩
  exact perTrip i member op present

/-- All six service axes are admitted from opaque, nonoverlapping iteration reservations.
The actual memory/protocol outputs are passed to the next invocation, including pending records.
-/
theorem verified {timing : SysParams} {env : String → Nat} {bound dataWidth : Nat}
    {supply : Supply} {factories : List VerifiedResources.FactoryFootprint}
    (group : Nat → CertifiedGroup timing env (VerifiedResources.factoryDemand factories))
    (memory : Nat → Lifetimes.Ledger) (protocol : Nat → Protocol.State) (n : Nat)
    (initialMemory : memory 0 = Lifetimes.initial (VerifiedResources.dataInputs dataWidth))
    (initialProtocol : protocol 0 = Protocol.initial [])
    (initialPeak : (memory 0).peak ≤ bound)
    (callee : ∀ i, i < n → ExecutionComposition.Certificate timing env (group i).ops
      (memory i) (protocol i) bound)
    (memoryOut : ∀ i h, (callee i h).memoryAfter = memory (i + 1))
    (protocolOut : ∀ i h, (callee i h).protocolAfter = protocol (i + 1))
    (ordered : ∀ i j, i < j → j < n →
      (group i).reservation.finishNs ≤ (group j).reservation.startNs)
    (reserved : ∀ i, i < n → ∀ axis,
      (group i).reservation.profile.capacity axis ≤ capacity supply axis)
    (qubits : bound ≤ supply.qubits)
    (supported : ∀ i, i < n → (group i).ops.all (VerifiedResources.supported env) = true)
    (factoryContracts : ∀ i, i < n →
      (group i).ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (durations : ∀ i, i < n → (group i).ops.all (timed timing env) = true)
    (returned : VerifiedResources.closed (memory n) = true)
    (complete : Protocol.complete (protocol n) = true) :
    ∃ result : VerifiedResources.Certificate timing env supply factories dataWidth
      (Materialize.asProgram ((List.range n).flatMap (fun i ↦ (group i).ops))),
      result.ledger = memory n ∧ result.ledger.peak ≤ bound := by
  have runs := ExecutionIterations.iterations
    (fun i ↦ (group i).ops) memory protocol initialPeak n callee memoryOut protocolOut
  rw [initialMemory, initialProtocol] at runs
  obtain ⟨execution, memoryEnd, protocolEnd⟩ := runs
  have machine := machine_check_of_reservations ((List.range n).map group)
    (ops := (List.range n).flatMap (fun i ↦ (group i).ops))
    (by simp only [List.flatMap_map]; exact List.Perm.refl _) supply
    (fun axis time ↦ sequential_load_bound _ (ordered_groups group n ordered) axis time
      (capacity supply axis) (by
        intro g member
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
        exact reserved i (List.mem_range.mp hi) axis))
    bound qubits (all_trips _ n _ durations)
  have closed := memoryEnd.symm ▸ returned
  have finished := protocolEnd.symm ▸ complete
  let result := ExecutionComposition.verified execution (all_trips _ n _ supported)
    (all_trips _ n _ factoryContracts) closed finished machine
  exact ⟨result, memoryEnd, execution.peakBound⟩

theorem completion {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (group : Nat → CertifiedGroup timing env extra)
    (n deadline : Nat)
    (ends : ∀ i, i < n → (group i).reservation.finishNs ≤ deadline) :
    TextResourceAudit.completionNs timing env
      ((List.range n).flatMap (fun i ↦ (group i).ops)) ≤ deadline := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, opMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, index, opMember⟩ := List.mem_flatMap.mp opMember
  have accepted := (group i).accepted
  simp only [GadgetServices.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    at accepted
  exact (accepted.1.2 _ (List.mem_map.mpr ⟨op, opMember, rfl⟩)).2.trans
    (ends i (List.mem_range.mp index))

#verify_clean ordered_groups
#verify_clean all_trips
#verify_clean verified
#verify_clean completion
end FormalRV.QParamSpecSys.IterationResources
