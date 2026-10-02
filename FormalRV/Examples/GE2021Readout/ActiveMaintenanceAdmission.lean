import FormalRV.Examples.GE2021Readout.ActiveMaintenanceChain

/-! Joint admission of the connected source components. All six service axes and the
resident physical-qubit peak use the canonical machine checker. Capacity changes reuse
the executions; this module fixes the same primitive latencies as its local contracts. -/
namespace FormalRV.Examples.GE2021Readout.ActiveMaintenanceAdmission
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def profile : Profile := ⟨12, 0, 1, 182, 12, 20⟩
def maintenanceGroups :
    List (CertifiedGroup Input.timing program.env (VerifiedResources.factoryDemand [])) :=
  [MaintenanceServices.group 9 729 39367 157626 9820440,
    MaintenanceServices.group 9 1458 59023 177282 19481040]
def groups := ActiveExtractionResources.groups 27 0 55 0 0 ++ maintenanceGroups
def physical := (ActiveExtractionResources.operations 27 0 55 0 0 ++
  MaintenanceIterations.operations 9 729 39367 157626 9820440) ++
  MaintenanceIterations.operations 9 1458 59023 177282 19481040

theorem exact_ops : groups.flatMap CertifiedGroup.ops = physical := by
  rw [groups, List.flatMap_append, ActiveExtractionResources.exact_ops]
  simp only [maintenanceGroups, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    MaintenanceServices.group,
    physical, List.append_assoc]

theorem normalized : NormalizedExecution.operations program.env ActiveMaintenanceChain.operations =
    physical := by
  have first := ActivePrefixCertificate.normalized
  have second := ActiveMaintenanceChain.normalized 1 0
  have third := ActiveMaintenanceChain.normalized 2 9660600
  change NormalizedExecution.operations program.env ((_ ++ _) ++ _) = _
  simp only [NormalizedExecution.operations, List.map_append] at first second third ⊢
  rw [first, second, third]
  rfl

theorem ordered : groups.Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by decide +kernel

theorem fits : ∀ item ∈ groups, ∀ axis,
    item.reservation.profile.capacity axis ≤ profile.capacity axis := by
  have checked : groups.all (fun item ↦ Axis.all.all (fun axis ↦
      decide (item.reservation.profile.capacity axis ≤ profile.capacity axis))) = true := by
    decide +kernel
  intro item member axis
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked item member)
    axis axis.mem_all)

theorem timed : physical.all (MachineContract.timed Input.timing program.env) = true := by
  have first := ActiveExtractionResources.timed 27 0 55 0 0
  have second := MaintenanceServices.timed 9 729 39367 157626 9820440
  have third := MaintenanceServices.timed 9 1458 59023 177282 19481040
  rw [physical, List.all_append, List.all_append]
  simp only [Bool.and_eq_true]
  exact ⟨⟨first, second⟩, third⟩

theorem admitted (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing program.env machine 2871 ActiveMaintenanceChain.operations
      (VerifiedResources.factoryDemand []) = true := by
  rw [OperandNormalizationAdmission.capacity, ← PayloadNormalization.capacity]
  change MachineContract.check Input.timing program.env machine 2871
    (NormalizedExecution.operations program.env ActiveMaintenanceChain.operations)
    (VerifiedResources.factoryDemand []) = true
  rw [normalized]
  apply machine_check_of_reservations groups (exact_ops.symm ▸ List.Perm.refl _) machine
  · intro axis time
    exact sequential_load_bound groups ordered axis time _
      (fun item member ↦ (fits item member axis).trans (capacities axis))
  · exact room
  · exact timed

/-- A concrete feasible schedule together with a lower bound for every admitted reschedule. -/
theorem bounds (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    (∃ result : ExecutionComposition.Certificate Input.timing program.env
        ActiveMaintenanceChain.operations (Lifetimes.initial (ResidentSurgery.inputs 2160))
        (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary ActiveMaintenanceChain.ports 29141640 2871
        result.memoryAfter result.protocolAfter ∧ result.protocolAfter.records.length = 59022) ∧
    MachineContract.check Input.timing program.env machine 2871 ActiveMaintenanceChain.operations
      (VerifiedResources.factoryDemand []) = true ∧
    TextResourceAudit.completionNs Input.timing program.env ActiveMaintenanceChain.operations ≤
      29141640 ∧
    (∀ candidate peak, ProgramResourceBounds.SameInstructions ActiveMaintenanceChain.operations
      candidate → MachineContract.check Input.timing program.env machine peak candidate
        (VerifiedResources.factoryDemand []) = true →
      342144000 ≤ machine.routedQubitsPerUs *
        TextResourceAudit.completionNs Input.timing program.env candidate) := by
  obtain ⟨saved, ready, records, _⟩ := ActiveMaintenanceChain.execution
  exact ⟨⟨saved, ready, records⟩, admitted machine room capacities,
    ActiveMaintenanceChain.completion,
    fun candidate peak ↦ ActiveMaintenanceChain.lower_every_machine machine peak candidate⟩

theorem baseline_admitted : MachineContract.check Input.timing program.env Input.supply 2871
    ActiveMaintenanceChain.operations (VerifiedResources.factoryDemand []) = true :=
  admitted Input.supply (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)

theorem fixed_routing_lower (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions ActiveMaintenanceChain.operations candidate)
    (accepted : MachineContract.check Input.timing program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    28512000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have lower := ActiveMaintenanceChain.lower_every_machine Input.supply peak candidate same accepted
  change 342144000 ≤ 12 * _ at lower
  omega

#verify_clean exact_ops
#verify_clean normalized
#verify_clean ordered
#verify_clean fits
#verify_clean timed
#verify_clean admitted
#verify_clean bounds
#verify_clean baseline_admitted
#verify_clean fixed_routing_lower
end FormalRV.Examples.GE2021Readout.ActiveMaintenanceAdmission
