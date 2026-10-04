import FormalRV.Examples.GE2021PreparationShared.CallerTrace
import FormalRV.QParamSpecSys.CallExecution.SavedStorageRule

/-! Physical lifetime composition reuses the same ready-port rule as opaque ownership.
Each preparation contributes its saved execution theorem, not a second circuit proof. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerPhysical
open FormalRV.System.SysProg QParamSpecSys Lifetimes
open CallMemoryRuleAssembly CallerSource CallerOwnership
open EncoderInput (env)
open RelocatedOperations (atEpoch)
set_option autoImplicit false
set_option Elab.async false

theorem returns (abase sbase epoch : Nat) :
    ((RelocatedResources.ledger abase sbase epoch).live.map Lease.key).Perm
      (CallerMemory.ports abase) := by
  have named : PreparationLoopMemory.resident.map (RetainedRelocation.rho abase sbase).qubit =
      CallerMemory.ports abase := by
    simp [PreparationLoopMemory.resident, RetainedRelocation.rho,
      RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
      RetainedRelocation.quantum, CallerMemory.ports, List.map_map, Nat.add_comm]
  exact named ▸ RelocatedResources.returned abase sbase epoch

theorem prepare (abase sbase epoch : Nat) :
    Rule Input.timing env (CallMemory.events env
      ((atEpoch abase sbase epoch).map CallMemory.Action.primitive))
      [] (CallerMemory.ports abase) epoch (epoch+11396320) 1358 := by
  have ran := RelocatedResources.lifetime abase sbase epoch
  apply SavedPrimitiveRule.of_run ran (returns abase sbase epoch)
    (RelocatedResources.ready abase sbase epoch) _ (RelocatedResources.peak abase sbase epoch)
    (Nat.le_add_right _ _) _
  · apply SavedStorageRule.clock_bound ran (Nat.zero_le _)
    intro op member
    exact (Nat.le_add_right _ _).trans
      ((TextResourceAudit.completion_le_iff _ _ _ _).mp
        (RelocatedResources.upper abase sbase epoch) _ (List.mem_map.mpr ⟨op, member, rfl⟩))
  · intro actual member
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_add_left _ _

def phase : Nat → List SysOp
  | 0 => atEpoch 17 13 7
  | 1 => [gate 17 11396327]
  | 2 => [release 17 11396367]
  | 3 => atEpoch 30000 40000 11396367
  | 4 => [gate 30000 22792687]
  | _ => [release 30000 22792727]

theorem phases : (List.range 6).flatMap phase = CallerTrace.operations := by
  simp only [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl,
    List.flatMap_cons, List.flatMap_nil, phase, List.append_nil]
  rfl

theorem phase_rule (i : Nat) (inside : i < 6) :
    Rule Input.timing env (CallMemory.events env ((phase i).map CallMemory.Action.primitive))
      (boundaryPorts i) (boundaryPorts (i+1)) (boundaryTime i) (boundaryTime (i+1)) 1358 := by
  interval_cases i
  · intro before incoming coherent
    exact prepare 17 13 7 before (incoming.later (by decide)) coherent
  · exact gate_rule 17 11396327
  · exact release_rule 17 11396367
  · exact prepare 30000 40000 11396367
  · exact gate_rule 30000 22792687
  · exact release_rule 30000 22792727

theorem rule : Rule Input.timing env (CallMemory.events env
    (CallerTrace.operations.map CallMemory.Action.primitive)) [] [] 0 22792727 1358 := by
  rw [← phases, ← SavedStorageRule.iteration_actions]
  apply iterations (fun i ↦ (phase i).map CallMemory.Action.primitive)
    boundaryPorts boundaryTime 1358 6 times_ordered
  · intro i inside
    interval_cases i <;> simp [boundaryPorts, CallerMemory.ports]
  · exact phase_rule

theorem execution : ∃ after,
    CallMemory.run Input.timing env (CallMemory.events env
      (CallerTrace.operations.map CallMemory.Action.primitive)) (CallMemory.initial []) =
        some after ∧ CallMemoryPortTransport.Boundary [] 22792727 1358 after ∧
          PrimitiveCallMemoryPorts.Coherent after :=
  rule _ (CallMemoryPortTransport.Boundary.of_closed
    (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])

noncomputable def certificate : CallMemory.Certificate Input.timing env
    (CallerTrace.operations.map CallMemory.Action.primitive) [] where
  final := execution.choose
  executed := execution.choose_spec.1
  uniqueInputs := by rfl
  closed := execution.choose_spec.2.1.closed.frames

theorem peak : certificate.final.outside.peak ≤ 1358 :=
  execution.choose_spec.2.1.closed.localPeak

theorem released : certificate.final.outside.live = [] :=
  List.map_eq_nil_iff.mp (List.perm_nil.mp execution.choose_spec.2.1.ports)

theorem sorted_lifetime : Lifetimes.run Input.timing env
    (CallLifetimeContract.ordered env CallerTrace.operations) (Lifetimes.initial []) =
      some certificate.final.outside := PrimitiveCallMemory.to_lifetime certificate

#verify_clean returns
#verify_clean prepare
#verify_clean phases
#verify_clean phase_rule
#verify_clean rule
#verify_clean execution
#verify_clean certificate
#verify_clean peak
#verify_clean released
#verify_clean sorted_lifetime
end FormalRV.Examples.GE2021PreparationShared.CallerPhysical
