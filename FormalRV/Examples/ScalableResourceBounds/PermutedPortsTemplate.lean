import FormalRV.Examples.ScalableResourceBounds.PermutedPorts
import FormalRV.QParamSpecSys.CallContracts.CallTemplateSynthesis

/-! Feed the contract assembled from register-order execution into the existing opaque caller
assembler. Every source, memory, full-window service, protocol and SSA obligation is retained. -/
namespace FormalRV.Examples.ScalableResourceBounds.PermutedPortsTemplate
open FormalRV.System.SysProg FormalRV.QParamSpecSys PermutedPorts
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def template := CallTemplateSynthesis.Template.ofProof localProof

theorem canonical_seed : CallTemplateSynthesis.seed timing specFields program.env
    "prepareSense" 0 2587 raw (raw.map CallMemory.Action.primitive) = some template :=
  CallTemplateSynthesis.seed_eq template

def caller := (CallTemplateSynthesis.assemble [template]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).get
    (by decide +kernel)

def admission := (SourceServices.certifyBlock timing
  (VerifiedResources.factoryDemand factories) specFields supply program caller).get
    (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem exact_source : Materialize.Expands program.gadgets program.witness [] [] 0
    program.body (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

theorem opaque_peak : admission.memory.final.peak = 3 := by decide +kernel

theorem full_call_lock : admission.memory.final.outside.live.map Lifetimes.Lease.busyUntil =
    [2587, 2587] := by decide +kernel

#verify_clean canonical_seed
#verify_clean caller
#verify_clean admission
#verify_clean complete
#verify_clean exact_source
#verify_clean all_services
#verify_clean opaque_peak
#verify_clean full_call_lock
end FormalRV.Examples.ScalableResourceBounds.PermutedPortsTemplate
