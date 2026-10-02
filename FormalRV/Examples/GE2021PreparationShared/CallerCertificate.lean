import FormalRV.Examples.GE2021PreparationShared.CallerFile
import FormalRV.Examples.GE2021PreparationShared.CallerExclusion
import FormalRV.Examples.GE2021PreparationShared.CallerSSA

/-! Canonical complete VM certificate for the actual two-call preparation control.
This is a reusable composition milestone, not the whole GE2021 Shor theorem. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerCertificate
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option Elab.async false

noncomputable def certificate : VMResources.Certificate RelocationInput.machineFields
    RelocationInput.fields RelocationInput.program where
  physical := CallerFile.physical
  source := {
    ownership := CallerExclusion.certificate
    services := CallerAdmission.certificate
    completion := CallerWitness.completed }

theorem upper : max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ 1358 ∧
    TextResourceAudit.completionNs Input.timing RelocationInput.program.env
      certificate.physical.execution.ops ≤ 22792727 :=
  ⟨certificate.qubits, CallerExecution.upper.2⟩

theorem lower {width : Nat} {body : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing RelocationInput.program.env
      Input.supply [] width body)
    (same : ProgramResourceBounds.SameInstructions
      certificate.physical.execution.ops candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
        candidate.ops := CallerFile.every_schedule candidate same

theorem realized_lower : 729 ≤ certificate.physical.execution.region.ledger.peak ∧
    19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
      certificate.physical.execution.ops :=
  lower certificate.physical.execution.region (List.Perm.refl _)

theorem all_call_reservations (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load certificate.source.services.block.groups axis time ≤
      MachineContract.capacity Input.supply axis := certificate.source.reserved_services axis time

theorem all_returns {finish : Nat}
    (event : SourceCompletion.Event Input.timing RelocationInput.program.gadgets
      RelocationInput.program.witness [] 0 RelocationInput.program.body finish) :
    finish ≤ 22792727 := certificate.source.call_returns event

theorem ssa : WholeTraceSSA.check RelocationInput.program.env
    certificate.physical.execution.ops = true := CallerSSA.actual

#verify_clean certificate
#verify_clean upper
#verify_clean lower
#verify_clean realized_lower
#verify_clean all_call_reservations
#verify_clean all_returns
#verify_clean ssa
end FormalRV.Examples.GE2021PreparationShared.CallerCertificate
