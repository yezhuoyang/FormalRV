import FormalRV.Examples.GE2021Readout.PreparationNormalization
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Composition.ClockCompletion
import FormalRV.QParamSpecSys.Normalization.OperandNormalizationAdmission
import FormalRV.QParamSpecSys.Services.GadgetServiceComposition
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkReuse
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Machine-sensitive admission and independent work lower bounds for the actual allocation
prefix. The timing table is fixed, while every service capacity and the caller's peak budget
are explicit. No decoder, factory, routing or classical service is silently charged here. -/
namespace FormalRV.Examples.GE2021Readout.PreparationResources
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices
open PreparationSource
open SurgerySource (env bindings)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option Elab.async false

def profile : Profile := ⟨1, 0, 0, 0, 0, 20⟩
def reservation : Reservation := ⟨0, 3240, profile⟩

theorem services : GadgetServices.check Input.timing env
    (VerifiedResources.factoryDemand []) reservation localOps = true := by decide +kernel

def group : CertifiedGroup Input.timing env (VerifiedResources.factoryDemand []) :=
  ⟨reservation, localOps, services⟩

theorem local_admission (machine : Supply) (peak : Nat) (room : peak ≤ machine.qubits)
    (servicesFit : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing env machine peak localOps
      (VerifiedResources.factoryDemand []) = true := by
  have accounted : localOps.Perm ([group].flatMap CertifiedGroup.ops) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, group]
    exact List.Perm.refl _
  apply machine_check_of_reservations [group] accounted machine
  · intro axis time
    apply sequential_load_bound [group] (by simp) axis time
    intro item member
    have same : item = group := List.mem_singleton.mp member
    subst item
    exact servicesFit axis
  · exact room
  · decide +kernel

/-- All canonical machine axes remain checked after transport to the printed source. -/
theorem source_admission (epoch : Nat) (machine : Supply) (peak : Nat)
    (room : peak ≤ machine.qubits)
    (servicesFit : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing env machine peak
      (PreparationSource.operations (bindings 0) [] epoch)
      (VerifiedResources.factoryDemand []) = true := by
  rw [OperandNormalizationAdmission.capacity, ← PayloadNormalization.capacity]
  change MachineContract.check Input.timing env machine peak
    (NormalizedExecution.operations env (PreparationSource.operations (bindings 0) [] epoch))
    (VerifiedResources.factoryDemand []) = true
  rw [normalized]
  have same : MachineContract.check Input.timing env machine peak
      (localOps.map (ClockTranslation.operation env epoch))
      (VerifiedResources.factoryDemand []) =
      MachineContract.check Input.timing env machine peak localOps
        (VerifiedResources.factoryDemand []) := by
    simp only [MachineContract.check, ClockTranslation.peak_shift, List.all_map, Function.comp_def]
    rfl
  rw [same]
  exact local_admission machine peak room servicesFit

theorem local_completion : TextResourceAudit.completionNs Input.timing env localOps = 3240 := by
  decide +kernel

theorem source_completion (epoch : Nat) : TextResourceAudit.completionNs Input.timing env
    (PreparationSource.operations (bindings 0) [] epoch) = epoch + 3240 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
  change TextResourceAudit.completionNs Input.timing env
    (NormalizedExecution.operations env (PreparationSource.operations (bindings 0) [] epoch)) = _
  rw [normalized, ClockTranslation.completion _ _ _ _ (by simp [localOps]), local_completion]
  omega

theorem local_work : ProgramResourceBounds.work Input.timing env [] .ancilla localOps =
    55200 := by decide +kernel

theorem source_work (epoch : Nat) : ProgramResourceBounds.work Input.timing env [] .ancilla
    (PreparationSource.operations (bindings 0) [] epoch) = 55200 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing env [] .ancilla
    (NormalizedExecution.operations env (PreparationSource.operations (bindings 0) [] epoch)) = _
  rw [normalized, ServiceWorkTransport.shift, local_work]

/-- Bound every admitted retiming and reordering, independently of the upper schedule. -/
theorem lower_every_machine (epoch : Nat) (machine : Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions
      (PreparationSource.operations (bindings 0) [] epoch) candidate)
    (accepted : MachineContract.check Input.timing env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    55200 ≤ machine.ancillaQubitsPerUs *
      TextResourceAudit.completionNs Input.timing env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .ancilla
  rw [source_work] at bound
  exact bound

theorem fixed_lower (epoch peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions
      (PreparationSource.operations (bindings 0) [] epoch) candidate)
    (accepted : MachineContract.check Input.timing env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    2760 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have bound := lower_every_machine epoch Input.supply peak candidate same accepted
  change 55200 ≤ 20 * _ at bound
  omega

#verify_clean services
#verify_clean local_admission
#verify_clean source_admission
#verify_clean local_completion
#verify_clean source_completion
#verify_clean local_work
#verify_clean source_work
#verify_clean lower_every_machine
#verify_clean fixed_lower
end FormalRV.Examples.GE2021Readout.PreparationResources
