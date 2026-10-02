import FormalRV.Examples.GE2021Readout.ClosedIterationExecution
import FormalRV.Examples.GE2021Readout.ActiveMaintenanceAdmission

/-! Resource admission of the closed first readout frame, including the final input transfer.
All capacity axes remain explicit premises. The earlier local proofs are reused unchanged. -/
namespace FormalRV.Examples.GE2021Readout.ClosedIterationResources
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def profile : Profile := ⟨12, 0, 1, 192, 12, 20⟩
def tailGroups := FinalizationSource.physical.map
  (PrimitiveServiceGroups.group Input.timing program.env (VerifiedResources.factoryDemand []))
def groups := ActiveMaintenanceAdmission.groups ++ tailGroups
def physical := ActiveMaintenanceAdmission.physical ++ FinalizationSource.physical

theorem exact_ops : groups.flatMap CertifiedGroup.ops = physical := by
  rw [groups, List.flatMap_append, ActiveMaintenanceAdmission.exact_ops]
  congr 1

theorem normalized : NormalizedExecution.operations program.env ClosedIterationExecution.operations =
    physical := by
  have first := ActiveMaintenanceAdmission.normalized
  have second := FinalizationSource.normalized
  change NormalizedExecution.operations program.env (_ ++ _) = _
  simp only [NormalizedExecution.operations, List.map_append] at first second ⊢
  rw [first, second]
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
  rw [physical, List.all_append]
  have tailTimed : FinalizationSource.physical.all
      (MachineContract.timed Input.timing program.env) = true := by decide +kernel
  rw [ActiveMaintenanceAdmission.timed, tailTimed]
  rfl

theorem admitted (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing program.env machine 2871 ClosedIterationExecution.operations
      (VerifiedResources.factoryDemand []) = true := by
  rw [OperandNormalizationAdmission.capacity, ← PayloadNormalization.capacity]
  change MachineContract.check Input.timing program.env machine 2871
    (NormalizedExecution.operations program.env ClosedIterationExecution.operations)
    (VerifiedResources.factoryDemand []) = true
  rw [normalized]
  apply machine_check_of_reservations groups (exact_ops.symm ▸ List.Perm.refl _) machine
  · intro axis time
    exact sequential_load_bound groups ordered axis time _
      (fun item member ↦ (fits item member axis).trans (capacities axis))
  · exact room
  · exact timed

/-- Both a concrete closed execution and a bound for every admitted retiming of its instructions.
The loop is a saved component frame; enclosing source transport is a separate obligation. -/
theorem bounds (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    (∃ result : ExecutionComposition.Certificate Input.timing program.env
        ClosedIterationExecution.operations (Lifetimes.initial (VerifiedResources.dataInputs 2187))
        (Protocol.initial []) 2871,
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true) ∧
    MachineContract.check Input.timing program.env machine 2871 ClosedIterationExecution.operations
      (VerifiedResources.factoryDemand []) = true ∧
    TextResourceAudit.completionNs Input.timing program.env ClosedIterationExecution.operations ≤
      29268715 ∧
    (∀ candidate peak, ProgramResourceBounds.SameInstructions ClosedIterationExecution.operations
      candidate → MachineContract.check Input.timing program.env machine peak candidate
        (VerifiedResources.factoryDemand []) = true →
      342144000 ≤ machine.routedQubitsPerUs *
        TextResourceAudit.completionNs Input.timing program.env candidate) := by
  obtain ⟨saved, _, closed, complete⟩ := ClosedIterationExecution.execution
  exact ⟨⟨saved, closed, complete⟩, admitted machine room capacities,
    ClosedIterationExecution.completion,
    fun candidate peak ↦ ClosedIterationExecution.lower_every_machine machine peak candidate⟩

theorem baseline_admitted : MachineContract.check Input.timing program.env Input.supply 2871
    ClosedIterationExecution.operations (VerifiedResources.factoryDemand []) = true :=
  admitted Input.supply (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)

theorem fixed_routing_lower (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions ClosedIterationExecution.operations candidate)
    (accepted : MachineContract.check Input.timing program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    28512000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have lower := ClosedIterationExecution.lower_every_machine Input.supply peak candidate same accepted
  change 342144000 ≤ 12 * _ at lower
  omega

theorem resident_qubit_lower (candidate : List SysOp) (ledger : Lifetimes.Ledger)
    (ran : Lifetimes.run Input.timing program.env candidate
      (Lifetimes.initial (VerifiedResources.dataInputs 2187)) = some ledger) :
    2187 ≤ ledger.peak := by
  have lower := Lifetimes.run_peak_mono ran
  simpa only [Lifetimes.initial, VerifiedResources.dataInputs, List.length_map,
    List.length_range] using lower

#verify_clean exact_ops
#verify_clean normalized
#verify_clean ordered
#verify_clean fits
#verify_clean timed
#verify_clean admitted
#verify_clean bounds
#verify_clean baseline_admitted
#verify_clean fixed_routing_lower
#verify_clean resident_qubit_lower
end FormalRV.Examples.GE2021Readout.ClosedIterationResources
