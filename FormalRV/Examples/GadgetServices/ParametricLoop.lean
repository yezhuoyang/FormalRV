import FormalRV.Examples.GadgetServices.ParametricCaller

/-! A loop calls the same symbolic local proof at two distinct bindings. The period is zero:
both opaque frames execute concurrently, consuming the two declared gate slots and data qubits.
-/
namespace FormalRV.Examples.GadgetServices.ParametricLoop
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

sys_certify_resources from "FormalRV/Examples/GadgetServices/parametric_loop.sysprog"

def caller := (compileUsing timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) ParametricCaller.proven 2 [] [] 0 program.body).get
    (by decide +kernel)

def admitted := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def vm_from_family : VMResources.Certificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem two_instantiated_calls : caller.groups.length = 2 ∧ caller.actions.length = 2 :=
  by decide +kernel

theorem same_operations : caller.groups.flatMap GadgetServices.CertifiedGroup.ops =
    ParametricCaller.caller.groups.flatMap GadgetServices.CertifiedGroup.ops := by decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem qubit_bound : max vm_from_family.physical.execution.region.ledger.peak
    vm_from_family.source.services.memory.final.peak ≤ 2 := vm_from_family.qubits

theorem hand_observation : TextResourceAudit.Matches certificate 2 100 := by decide +kernel

#verify_clean caller
#verify_clean admitted
#verify_clean vm_from_family
#verify_clean two_instantiated_calls
#verify_clean same_operations
#verify_clean all_services
#verify_clean qubit_bound
#verify_clean hand_observation
end FormalRV.Examples.GadgetServices.ParametricLoop
