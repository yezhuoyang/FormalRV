import FormalRV.Examples.GE2021Readout.ReadoutCall
import FormalRV.Examples.GE2021Readout.ReadoutOwnership
import FormalRV.Examples.GE2021Readout.ReadoutReturns
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly
import FormalRV.QParamSpecSys.Commands.VMResources

/-! Full canonical VM resource admission for the complete compiled small-readout program.
The root uses one sealed readout contract. Bounds refer to the actual listing and machine;
the universal routing-work floor is kept distinct from this schedule's opaque return time.
This parameter witness is not the complete RSA-2048 Shor workload. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutVM
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

noncomputable def memory := SourceAdmissionAssembly.copyMemoryActions ReadoutCall.memory
  ReadoutCall.block.actions ReadoutCall.actions.symm

theorem memory_peak : memory.final.peak = 2871 := ReadoutCall.peak

noncomputable def services : SourceServices.Certificate Input.timing
    (VerifiedResources.factoryDemand []) Input.programFields Input.supply Input.program :=
  SourceAdmissionAssembly.ofPeak Input.timing (VerifiedResources.factoryDemand [])
    Input.programFields Input.supply Input.program ReadoutCall.block
    (by decide +kernel) ReadoutCall.services ReadoutDeclarations.writtenTotals (by rfl)
    (by decide +kernel) Input.budget (by decide +kernel) memory 2871 memory_peak
    (by decide +kernel) (by decide +kernel)

noncomputable def certificate : VMResources.Certificate Input.machineFields Input.programFields
    Input.program where
  physical := ReadoutFile.certificate
  source := ⟨ReadoutOwnership.certificate, services, ReadoutReturns.authored⟩

theorem same_source : certificate.source.services.block.groups.flatMap
    GadgetServices.CertifiedGroup.ops = certificate.physical.execution.ops := certificate.same_source

theorem upper : max certificate.physical.execution.region.ledger.peak
    certificate.source.services.memory.final.peak ≤ 2871 ∧
    (∀ finish, SourceCompletion.Event Input.timing Input.program.gadgets Input.program.witness
      [] 0 Input.program.body finish → finish ≤ 116787945) := by
  exact ⟨max_le ReadoutFile.physical_bounds.2.1 memory_peak.le,
    fun _ event ↦ ReadoutReturns.all_returns event⟩

theorem authored_budget : max certificate.physical.execution.region.ledger.peak
    certificate.source.services.memory.final.peak ≤ Input.budget.qubits := certificate.qubits

theorem machine_qubits : max certificate.physical.execution.region.ledger.peak
    certificate.source.services.memory.final.peak ≤ Input.supply.qubits := certificate.machine_qubits

theorem machine_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load certificate.source.services.block.groups axis time ≤
      MachineContract.capacity Input.supply axis := certificate.source.reserved_services axis time

theorem qubit_floor {machine : MachineContract.Supply} {candidate : SysProg}
    (admitted : VerifiedResources.Certificate Input.timing Input.program.env machine []
      2187 candidate) : 2187 ≤ admitted.ledger.peak := ReadoutFile.qubit_floor admitted

/-- This lower bound ranges over all admitted reorderings and retimings of the same work. -/
theorem time_floor (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions certificate.physical.execution.ops candidate)
    (admitted : MachineContract.check Input.timing Input.program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    85536000 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate :=
  ReadoutFile.time_floor candidate peak same admitted

/-- The lower bounds printed in the file hold for every independently admitted schedule
of the same work. The stronger routing theorem discharges the printed time minimum. -/
theorem authored_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing Input.program.env Input.supply []
      2187 body)
    (same : ProgramResourceBounds.SameInstructions certificate.physical.execution.ops candidate.ops) :
    AuthoredResourceSpec.required Input.programFields "peak_qubits_min" = some 2187 ∧
    AuthoredResourceSpec.required Input.programFields "runtime_ns_min" = some 12700 ∧
    2187 ≤ candidate.ledger.peak ∧
    12700 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate.ops := by
  refine ⟨Input.written_program_bounds.2.2.1, Input.written_program_bounds.2.2.2,
    qubit_floor candidate, ?_⟩
  exact (by decide : 12700 ≤ 85536000).trans
    (time_floor candidate.ops candidate.ledger.peak same candidate.capacity)

#verify_clean memory
#verify_clean memory_peak
#verify_clean services
#verify_clean certificate
#verify_clean same_source
#verify_clean upper
#verify_clean authored_budget
#verify_clean machine_qubits
#verify_clean machine_services
#verify_clean qubit_floor
#verify_clean time_floor
#verify_clean authored_lower
end FormalRV.Examples.GE2021Readout.ReadoutVM
