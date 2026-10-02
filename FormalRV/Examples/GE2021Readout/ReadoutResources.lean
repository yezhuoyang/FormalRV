import FormalRV.Examples.GE2021Readout.ReadoutStatic
import FormalRV.Examples.GE2021Readout.ReadoutCompletion
import FormalRV.Examples.GE2021Readout.ReadoutRoutingWork
import FormalRV.Examples.GE2021Readout.ReadoutServiceCapacity

/-! Strict physical admission of the complete compiled small readout, using the actual root
expansion and authored machine. Opaque source-frame admission is a separate obligation. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutResources
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource MachineContract
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

noncomputable def execution := ReadoutExecution.execution.choose

/-- Changing service capacities reuses the execution proof; primitive latencies stay fixed. -/
noncomputable def certificate (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, ReadoutServices.profile.capacity axis ≤ capacity machine axis) :
    VerifiedResources.Certificate Input.timing program.env machine [] 2187
      (Materialize.asProgram ReadoutAssembly.rootOps) :=
  ExecutionComposition.verified execution ReadoutStatic.root.1 ReadoutStatic.root.2
    ReadoutExecution.execution.choose_spec.2.1 ReadoutExecution.execution.choose_spec.2.2.1
    (ReadoutServices.admitted machine 2871 room capacities)

theorem peak (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, ReadoutServices.profile.capacity axis ≤ capacity machine axis) :
    (certificate machine room capacities).ledger.peak ≤ 2871 := execution.peakBound

theorem budget (machine : Supply) (room : 2871 ≤ machine.qubits)
    (capacities : ∀ axis, ReadoutServices.profile.capacity axis ≤ capacity machine axis) :
    Input.budget.check (certificate machine room capacities) = true := by
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rw [Input.written_program_bounds.1]
    exact (peak machine room capacities).trans (by decide)
  · rw [Input.written_program_bounds.2.1]
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp
      (ReadoutCompletion.root_completion.trans (by decide))

noncomputable def baseline := certificate Input.supply (by decide +kernel)
  (by intro axis; cases axis <;> decide +kernel)

/-- Source-linked upper admission, printed upper/lower clauses, and all alternative schedules.
The routing floor allows arbitrary reordering and retiming, retaining instruction multiplicity. -/
theorem bounds :
    Materialize.Expands Input.program.gadgets Input.program.witness [] [] 0
      Input.program.body baseline.ops ∧
    AuthoredResourceSpec.machineBinds Input.machineFields Input.program
      Input.timing Input.supply = true ∧
    Input.budget.check baseline = true ∧
    2187 ≤ baseline.ledger.peak ∧ baseline.ledger.peak ≤ 2871 ∧
    TextResourceAudit.completionNs Input.timing program.env baseline.ops ≤ 107127345 ∧
    (∀ candidate peak, ProgramResourceBounds.SameInstructions baseline.ops candidate →
      MachineContract.check Input.timing program.env Input.supply peak candidate
        (VerifiedResources.factoryDemand []) = true →
      85536000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate) :=
  ⟨ReadoutAssembly.root_source, Input.machine_bound, budget _ _ _,
    ProgramResourceBounds.data_qubit_floor baseline, peak _ _ _,
    ReadoutCompletion.root_completion, fun candidate peak ↦
      ReadoutRoutingWork.fixed_floor peak candidate⟩

theorem all_services (axis : Axis) (time : Nat) :
    Laws.loadAt (weight Input.timing program.env axis (extra := VerifiedResources.factoryDemand []))
      (traceWindows Input.timing program.env ReadoutAssembly.rootOps) time ≤
        capacity Input.supply axis := VerifiedResources.services_fit baseline axis time

noncomputable def tight := certificate ReadoutServiceCapacity.tight (by decide +kernel)
  (by intro axis; cases axis <;> decide +kernel)
noncomputable def wider := certificate ReadoutServiceCapacity.wider (by decide +kernel)
  (by intro axis; cases axis <;> decide +kernel)

theorem written_lower_bounds :
    AuthoredResourceSpec.required Input.programFields "peak_qubits_min" = some 2187 ∧
    AuthoredResourceSpec.required Input.programFields "runtime_ns_min" = some 12700 ∧
    2187 ≤ baseline.ledger.peak ∧
    ∀ candidate peak, ProgramResourceBounds.SameInstructions baseline.ops candidate →
      MachineContract.check Input.timing program.env Input.supply peak candidate
        (VerifiedResources.factoryDemand []) = true →
      12700 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  refine ⟨Input.written_program_bounds.2.2.1, Input.written_program_bounds.2.2.2,
    ProgramResourceBounds.data_qubit_floor baseline, ?_⟩
  intro candidate peak same admitted
  exact (by decide : 12700 ≤ 85536000).trans
    (ReadoutRoutingWork.fixed_floor peak candidate same admitted)

#verify_clean certificate
#verify_clean peak
#verify_clean budget
#verify_clean baseline
#verify_clean bounds
#verify_clean all_services
#verify_clean tight
#verify_clean wider
#verify_clean written_lower_bounds
end FormalRV.Examples.GE2021Readout.ReadoutResources
