import FormalRV.Examples.GE2021PreparationShared.RetainedPublic
import FormalRV.QParamSpecSys.Public.PublicGadgetClock
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkInterval
import FormalRV.QParamSpecSys.Composition.ClockCompletion

/-! Reuse the complete returning preparation contract at every entry epoch.
The implementation remains the exact parsed preparation body with opaque extraction calls.
Both the concrete completion bound and the scheduling-independent elapsed lower bound
are relative to entry, not to the beginning of the enclosing program. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedClock
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput RetainedPreparation
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem nonempty : ops ≠ [] := by
  intro empty
  have work := RetainedStorage.routing_work
  rw [empty] at work
  contradiction

theorem child_nonempty : RetainedPublic.child.groups.flatMap GadgetServices.CertifiedGroup.ops ≠ [] := by
  rw [RetainedPublic.exact_ops]
  exact nonempty

noncomputable def child (epoch : Nat) : SourceServices.Block Input.timing
    RetainedInput.program.gadgets [] RetainedInput.fields (VerifiedResources.factoryDemand [])
    [] ["prepareYReturn"] (0 + epoch) RetainedInput.gadget.body :=
  PublicGadgetClock.child (locals := []) (active := []) (offset := 0)
    (name := "prepareYReturn") (args := []) (time := RetainedPublic.time)
    (gadget := RetainedInput.gadget) RetainedPublic.child epoch

noncomputable def certificate (epoch : Nat) : PublicGadgetContract.Certificate
    (locals := []) (active := []) (offset := 0 + epoch)
    (name := "prepareYReturn") (args := []) (time := RetainedPublic.time)
    (gadget := RetainedInput.gadget) RetainedInput.interfaces (child epoch) :=
  PublicGadgetClock.certificate (locals := []) (active := []) (offset := 0)
    (name := "prepareYReturn") (args := []) (time := RetainedPublic.time)
    (gadget := RetainedInput.gadget) RetainedPublic.child
    RetainedPublic.certificate (by rfl) child_nonempty epoch

noncomputable def call (epoch : Nat) := PublicGadgetContract.close (locals := []) (active := [])
  (offset := 0 + epoch) (name := "prepareYReturn") (args := []) (time := RetainedPublic.time)
  (gadget := RetainedInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl)
  (child epoch) (certificate epoch)

theorem one_opaque_action (epoch : Nat) : (call epoch).actions.length = 1 := rfl
theorem one_service_reservation (epoch : Nat) : (call epoch).groups.length = 1 := rfl

theorem exact_ops (epoch : Nat) :
    (child epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      ops.map (ClockTranslation.operation env epoch) := by
  rw [child, PublicGadgetClock.operations, RetainedPublic.exact_ops]
  rfl

theorem upper (epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env
      ((child epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) ≤ epoch + 11396320 := by
  rw [exact_ops, ClockTranslation.completion _ _ _ _ nonempty]
  exact (Nat.add_le_add_right RetainedPreparation.upper epoch).trans_eq (Nat.add_comm _ _)

/-- The public lower bound remains elapsed time for every independently admitted
schedule, including arbitrary reorderings. No saved schedule is assumed. -/
theorem every_schedule (epoch : Nat) {candidate : List SysOp} {after : Lifetimes.Ledger}
    (same : ProgramResourceBounds.SameInstructions ops candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (ran : Lifetimes.run Input.timing env candidate (Lifetimes.initial []) = some after)
    (returned : (after.live.map Lifetimes.Lease.key).Perm PreparationLoopMemory.resident)
    (admitted : MachineContract.check Input.timing env Input.supply after.peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    729 ≤ after.peak ∧
      epoch + 9743500 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have qubits := (RetainedStorage.every_schedule same ran returned admitted).1
  have time := ServiceWorkInterval.every_schedule same admitted .routing epoch begins
  rw [RetainedStorage.routing_work] at time
  change 116922000 ≤ 12 * (_ - epoch) at time
  exact ⟨qubits, by omega⟩

noncomputable def storage (epoch : Nat) := ClockLifetimeContract.shift RetainedStorage.storage epoch

theorem lifetime (epoch : Nat) : Lifetimes.run Input.timing env
    (ops.map (ClockTranslation.operation env epoch)) (Lifetimes.initial []) =
      some (storage epoch).ledger := by
  have ran := (storage epoch).lifetime
  simpa only [storage, ClockLifetimeContract.ordered, RetainedPreparation.ordered,
    ClockLifetimeContract.borrowed, RetainedPreparation.borrowed] using ran

theorem machine_admission (epoch : Nat) (supply : MachineContract.Supply)
    (qubits : 1358 ≤ supply.qubits)
    (room : ∀ axis, RetainedServices.parent.profile.capacity axis ≤
      MachineContract.capacity supply axis) :
    MachineContract.check Input.timing env supply (storage epoch).ledger.peak
      (ops.map (ClockTranslation.operation env epoch)) (VerifiedResources.factoryDemand []) = true := by
  apply GadgetServices.machine_check_of_reservations (child epoch).groups
    (List.Perm.of_eq (exact_ops epoch).symm) supply
  · intro axis time
    exact ((certificate epoch).services axis time).trans (room axis)
  · rw [storage, ClockLifetimeContract.shift_peak]
    exact RetainedPreparation.physical_peak.trans qubits
  · simpa only [List.all_map, MachineContract.timed, ClockTranslation.operation,
      Function.comp_def] using RetainedBoundary.timed

/-- The shifted lower-bound class is inhabited by the very implementation whose
concrete upper bound and complete public contract were just transported. -/
theorem realized_bounds (epoch : Nat) :
    729 ≤ (storage epoch).ledger.peak ∧ (storage epoch).ledger.peak ≤ 1358 ∧
      epoch + 9743500 ≤ TextResourceAudit.completionNs Input.timing env
        (ops.map (ClockTranslation.operation env epoch)) ∧
      TextResourceAudit.completionNs Input.timing env
        (ops.map (ClockTranslation.operation env epoch)) ≤ epoch + 11396320 := by
  have identical : ProgramResourceBounds.SameInstructions ops
      (ops.map (ClockTranslation.operation env epoch)) := by
    unfold ProgramResourceBounds.SameInstructions
    simp only [List.map_map, Function.comp_def, ProgramResourceBounds.withoutStart,
      ClockTranslation.operation]
    exact List.Perm.refl _
  have returned : ((storage epoch).ledger.live.map Lifetimes.Lease.key).Perm
      PreparationLoopMemory.resident := by
    rw [storage, ClockLifetimeContract.shift_keys]
    exact RetainedPreparation.ports
  have lower := every_schedule epoch identical (by
    intro actual member
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_add_left _ _) (lifetime epoch) returned
      (machine_admission epoch Input.supply (by decide) (by intro axis; cases axis <;> decide))
  refine ⟨lower.1, ?_, lower.2, ?_⟩
  · rw [storage, ClockLifetimeContract.shift_peak]
    exact RetainedPreparation.physical_peak
  · rw [← exact_ops]
    exact upper epoch

#verify_clean nonempty
#verify_clean child_nonempty
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean one_service_reservation
#verify_clean exact_ops
#verify_clean upper
#verify_clean every_schedule
#verify_clean storage
#verify_clean lifetime
#verify_clean machine_admission
#verify_clean realized_bounds
end FormalRV.Examples.GE2021PreparationShared.RetainedClock
