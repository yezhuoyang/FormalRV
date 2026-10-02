import FormalRV.Examples.GE2021Readout.ActivePrefixCertificate

/-! Cheap capacity specializations reuse the entire saved source and execution proof.
The timing model is fixed. A wider machine permits the same schedule; it does not by itself
prove that an optimizer will find a faster schedule. -/
namespace FormalRV.Examples.GE2021Readout.CapacityInstances
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices GE2021Round
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 100000
set_option Elab.async false

def tight : Supply := ⟨2871, 0, 12, 0, 12, 12, 20⟩
def wider : Supply := ⟨5000, 40, 192, 24, 384, 24, 40⟩

theorem tight_fits (axis : Axis) :
    ActiveExtractionResources.profile.capacity axis ≤ capacity tight axis := by
  cases axis <;> decide +kernel

theorem wider_fits (axis : Axis) :
    ActiveExtractionResources.profile.capacity axis ≤ capacity wider axis := by
  cases axis <;> decide +kernel

theorem tight_execution :
    Expands Input.program.gadgets ActivePrefixCertificate.globals [] [] 0
      ActivePrefixCertificate.fragment ActivePrefixCertificate.operations ∧
    ∃ result : ExecutionComposition.Certificate Input.timing Resource.program.env
        ActivePrefixCertificate.operations (Lifetimes.initial (ResidentSurgery.inputs 2160))
        (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (ResidentSurgery.outputs 2160) 9820440 2871
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 19710 ∧
      MachineContract.check Input.timing Resource.program.env tight 2871
        ActivePrefixCertificate.operations (VerifiedResources.factoryDemand []) = true ∧
      TextResourceAudit.completionNs Input.timing Resource.program.env
        ActivePrefixCertificate.operations ≤ 9820440 :=
  ActivePrefixCertificate.certified 1458 tight (by decide +kernel) tight_fits

theorem wider_admission : MachineContract.check Input.timing Resource.program.env wider 2871
    ActivePrefixCertificate.operations (VerifiedResources.factoryDemand []) = true :=
  ActivePrefixCertificate.admitted 1458 wider (by decide +kernel) wider_fits

/-- Every execution from these resident inputs has at least their initial qubit footprint,
regardless of instruction order or the service capacities. -/
theorem resident_qubit_floor (extra : Nat) (ops : List SysOp) (ledger : Lifetimes.Ledger)
    (ran : Lifetimes.run Input.timing Resource.program.env ops
      (Lifetimes.initial (ResidentSurgery.inputs (702+extra))) = some ledger) :
    729+extra ≤ ledger.peak := by
  have floor := Lifetimes.run_peak_mono ran
  simp only [Lifetimes.initial, ResidentSurgery.inputs, VerifiedResources.dataInputs,
    List.length_map, List.length_range] at floor
  omega

/-- This schedule is impossible below 12 qubits/us even if every other capacity is enlarged.
The contradiction uses conserved work and the independently proved completion bound. -/
theorem insufficient_routing (machine : Supply) (peak : Nat)
    (small : machine.routedQubitsPerUs ≤ 11) :
    MachineContract.check Input.timing Resource.program.env machine peak
      ActivePrefixCertificate.operations (VerifiedResources.factoryDemand []) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have work := ActivePrefixCertificate.lower_every_machine machine peak
    ActivePrefixCertificate.operations (List.Perm.refl _) accepted
  have bound := Nat.mul_le_mul small ActivePrefixCertificate.completion
  omega

theorem tight_lower (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ActivePrefixCertificate.operations candidate)
    (accepted : MachineContract.check Input.timing Resource.program.env tight peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    9558000 ≤ TextResourceAudit.completionNs Input.timing Resource.program.env candidate := by
  have work := ActivePrefixCertificate.lower_every_machine tight peak candidate same accepted
  change 114696000 ≤ 12 * TextResourceAudit.completionNs Input.timing Resource.program.env
    candidate at work
  omega

/-- The million-round service theorem is one instantiation, with no loop materialization. -/
theorem million_rounds : MachineContract.check Input.timing Resource.program.env tight 2871
    (ActiveExtractionResources.operations 1000000 0 55 0 0)
      (VerifiedResources.factoryDemand []) = true :=
  ActiveExtractionResources.admitted 1000000 0 55 0 0 2871 tight (by decide +kernel) tight_fits

#verify_clean tight_fits
#verify_clean wider_fits
#verify_clean tight_execution
#verify_clean wider_admission
#verify_clean resident_qubit_floor
#verify_clean insufficient_routing
#verify_clean tight_lower
#verify_clean million_rounds
end FormalRV.Examples.GE2021Readout.CapacityInstances
