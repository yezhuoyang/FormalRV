import FormalRV.Examples.GE2021PreparationShared.AncillaBoundary
import FormalRV.Examples.GE2021PreparationShared.AncillaAdmission
import FormalRV.QParamSpecSys.LowerBounds.CompactServiceWork

/-! Admission of the saved ancilla extraction on the actual printed machine, on all service
axes. The lower time quantifies over every admitted retiming of the same instruction multiset.
Pending syndrome records are an explicit output, discharged by the enclosing decoder contract. -/
namespace FormalRV.Examples.GE2021PreparationShared.AncillaMachine
open FormalRV.System.SysProg QParamSpecSys GE2021Round MachineContract
open AncillaLeaf (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem timed : Input.operations.all (MachineContract.timed Input.timing env) = true := by
  sys_check_operations

theorem profile_fits (axis : Axis) :
    AncillaBoundary.profile.capacity axis ≤ capacity Input.supply axis := by
  cases axis <;> decide +kernel

theorem services_fit (axis : Axis) (time : Nat) :
    Laws.loadAt (weight Input.timing env axis (extra := VerifiedResources.factoryDemand []))
      (traceWindows Input.timing env Input.operations) time ≤ capacity Input.supply axis := by
  have bound := GadgetServices.check_load_bound AncillaBoundary.services.accepted axis time
  apply bound.trans
  change (if 0 ≤ time ∧ time < 353800 then AncillaBoundary.profile.capacity axis else 0) ≤ _
  split
  · exact profile_fits axis
  · exact Nat.zero_le _

theorem machine_admitted : MachineContract.check Input.timing env Input.supply 1358
    Input.operations (VerifiedResources.factoryDemand []) = true := by
  apply GadgetServices.machine_check_of_reservations [AncillaBoundary.services]
    (by change Input.operations.Perm (Input.operations ++ []); simp) Input.supply
  · intro axis time
    change (if 0 ≤ time ∧ time < 353800 then AncillaBoundary.profile.capacity axis else 0) + 0 ≤ _
    simp only [Nat.add_zero]
    split
    · exact profile_fits axis
    · exact Nat.zero_le _
  · decide +kernel
  · exact timed

theorem upper : AncillaBoundary.storage.ledger.peak = 1358 ∧
    ∀ op ∈ Input.operations, op.startAt.toNs env + opHoldNsAt Input.timing env op.kind ≤ 353800 := by
  refine ⟨AncillaLeaf.peak, ?_⟩
  have windows := AncillaBoundary.storage.windows
  rw [AncillaBoundary.ordered] at windows
  intro op member
  exact (of_decide_eq_true (List.all_eq_true.mp windows op member)).2

theorem work_from_saved_claims (axis : Axis) :
    ProgramResourceBounds.work Input.timing env [] axis Input.operations =
      ServiceWorkReuse.area (LeafServices.claims axis) := by
  have transport : ProgramResourceBounds.work Input.timing env [] axis Input.operations =
      ProgramResourceBounds.work Resource.timing Resource.program.env Resource.factories
        axis LeafInput.leafOps := AncillaBoundary.compulsory_work axis
  rw [transport, CompactServiceWork.work_from_claims]
  exact congrArg ServiceWorkReuse.area (LeafServices.claims_exact axis)

theorem routing_work : ProgramResourceBounds.work Input.timing env [] .routing
    Input.operations = 4212000 := by
  rw [work_from_saved_claims]
  decide +kernel

theorem lower (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions Input.operations candidate)
    (admitted : MachineContract.check Input.timing env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    351000 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work] at bound
  change 4212000 ≤ 12 * TextResourceAudit.completionNs Input.timing env candidate at bound
  omega

theorem retiming_class_inhabited : ∃ candidate peak,
    ProgramResourceBounds.SameInstructions Input.operations candidate ∧
      MachineContract.check Input.timing env Input.supply peak candidate
        (VerifiedResources.factoryDemand []) = true :=
  ⟨Input.operations, 1358, List.Perm.refl _, machine_admitted⟩

#verify_clean timed
#verify_clean profile_fits
#verify_clean services_fit
#verify_clean machine_admitted
#verify_clean upper
#verify_clean work_from_saved_claims
#verify_clean routing_work
#verify_clean lower
#verify_clean retiming_class_inhabited
end FormalRV.Examples.GE2021PreparationShared.AncillaMachine
