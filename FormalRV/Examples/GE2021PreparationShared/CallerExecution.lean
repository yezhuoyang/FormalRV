import FormalRV.Examples.GE2021PreparationShared.CallerPhysical
import FormalRV.Examples.GE2021PreparationShared.CallerProtocol
import FormalRV.Examples.GE2021PreparationShared.CallerPrimitiveAdmission
import FormalRV.Examples.GE2021PreparationShared.CallerLowerBounds
import FormalRV.Examples.GE2021PreparationShared.CallerAdmission
import FormalRV.QParamSpecSys.Closed.ClosedProgramEnvironment

/-! The exact source trace has a real physical/protocol execution, with upper and
independent scheduling lower bounds. No local gadget run is replayed by this assembly.
Declared register bounds and whole-call source exclusion remain full-file obligations. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerExecution
open FormalRV.System.SysProg QParamSpecSys
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

theorem lifetime : Lifetimes.run Input.timing env CallerTrace.operations
    (Lifetimes.initial []) = some CallerPhysical.certificate.final.outside := by
  have saved := CallerPhysical.sorted_lifetime
  rw [PublicProtocolCoordinates.ordered CallerProtocol.execution.choose_spec.1] at saved
  exact saved

noncomputable def composed : ExecutionComposition.Certificate Input.timing env
    CallerTrace.operations (Lifetimes.initial []) (Protocol.initial []) 1358 where
  memoryAfter := CallerPhysical.certificate.final.outside
  protocolAfter := CallerProtocol.execution.choose
  lifetime := lifetime
  protocol := CallerProtocol.execution.choose_spec.1
  peakBound := CallerPhysical.peak

theorem machine : MachineContract.check Input.timing env Input.supply 1358
    CallerTrace.operations (VerifiedResources.factoryDemand []) = true :=
  GadgetServices.machine_check_of_reservations CallerSource.block.groups
    (List.Perm.of_eq CallerTrace.exact_ops.symm) Input.supply CallerServices.all_axes
    1358 (by decide) CallerPrimitiveAdmission.timed

noncomputable def region : VerifiedResources.Certificate Input.timing env Input.supply [] 0
    (Materialize.asProgram CallerTrace.operations) :=
  ExecutionComposition.verified composed CallerPrimitiveAdmission.supported
    CallerPrimitiveAdmission.factories
    (by change VerifiedResources.closed CallerPhysical.certificate.final.outside = true
        simp only [VerifiedResources.closed, CallerPhysical.released, List.all_nil])
    CallerProtocol.execution.choose_spec.2.1 machine

noncomputable def actual : VerifiedResources.Certificate Input.timing
    RelocationInput.program.env Input.supply [] 0 (Materialize.asProgram CallerTrace.operations) :=
  ClosedEnvironmentResources.certificate env RelocationInput.program.env region CallerTrace.closed

theorem lower : 729 ≤ actual.ledger.peak ∧
    19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
      actual.ops := CallerLowerBounds.every_schedule actual (List.Perm.refl _)

theorem upper : actual.ledger.peak ≤ 1358 ∧
    TextResourceAudit.completionNs Input.timing RelocationInput.program.env actual.ops ≤
      22792727 := by
  refine ⟨CallerPhysical.peak, ?_⟩
  change TextResourceAudit.completionNs Input.timing RelocationInput.program.env
    CallerTrace.operations ≤ _
  rw [ClosedProgramEnvironment.completion Input.timing env RelocationInput.program.env
    CallerTrace.operations CallerTrace.closed]
  exact CallerTrace.upper

/-- Both physical allocation and whole-call reservations fit the printed qubit budget. -/
theorem peak : max actual.ledger.peak CallerAdmission.certificate.memory.final.peak ≤ 1358 :=
  max_le upper.1 CallerAdmission.memory_bound

theorem machine_binding : AuthoredResourceSpec.machineBinds RelocationInput.machineFields
    RelocationInput.program Input.timing Input.supply = true :=
  RelocatedResources.machine_binding

#verify_clean lifetime
#verify_clean composed
#verify_clean machine
#verify_clean region
#verify_clean actual
#verify_clean lower
#verify_clean upper
#verify_clean peak
#verify_clean machine_binding
end FormalRV.Examples.GE2021PreparationShared.CallerExecution
