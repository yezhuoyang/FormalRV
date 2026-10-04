import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.CallContracts.SingleGateCall

/-! A positive-period text loop reuses a symbolic gadget proof at each offset, mixed with
explicit ancilla preparation and release. The physical trace is independently certified.
-/
namespace FormalRV.Examples.GadgetServices.TimedParametricLoop
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

sys_certify_resources from "FormalRV/Examples/GadgetServices/timed_parametric_loop.sysprog"

def context : SingleGateCall.Context where
  timing := timing
  globals := program.witness
  gadgets := program.gadgets
  fields := specFields
  factories := factories
  name := "pulse"
  formal := "q"
  span := 1000
  positive := by decide +kernel
  durationFits := by decide +kernel
  found := by decide +kernel
  namedProfile := by decide +kernel
  namedBudget := by decide +kernel
  namedReturn := by decide +kernel

def caller := (compileUsing timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) (SingleGateCall.family context).regions
    5 [] [] 0 program.body).get (by decide +kernel)

def admitted := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def vm_from_family : VMResources.Certificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem hand_observation : TextResourceAudit.Matches certificate 2 3000 := by decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem qubit_bound : max vm_from_family.physical.execution.region.ledger.peak
    vm_from_family.source.services.memory.final.peak ≤ 2 := vm_from_family.qubits

theorem source_exact : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem ancilla_work : ProgramResourceBounds.work timing program.env factories .ancilla
    certificate.execution.region.ops = 3000 := by decide +kernel

/-- Three preparations require 3,000 ns at one qubit/us under every legal retiming.
The emitted schedule attains this floor, including the full opaque return horizon. -/
theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions certificate.execution.region.ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 3000 ≤ finish := by
  have bound := ProgramResourceBounds.every_schedule_work_floor
    certificate.execution.region.ops candidate same .ancilla finish ends
  rw [ancilla_work] at bound
  have capacity : MachineContract.capacity supply .ancilla = 1 := by decide +kernel
  simpa only [capacity, Nat.one_mul] using bound

theorem insufficient_ancilla_bandwidth_refused :
    (certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with ancillaQubitsPerUs := 0} program caller).isNone := by decide +kernel

/-- A timing change requires re-instantiating the local proof with the new latency. -/
def slowerContext : SingleGateCall.Context :=
  {context with
    timing := {timing with gate1qNs := 250}
    positive := by decide +kernel
    durationFits := by decide +kernel}

def shifted : SingleGateCall.Invocation := ⟨[("index", 0)], ["outer"], 700,
  .var "index", ⟨.lit 2, .us⟩⟩

def shiftedEntry := SingleGateCall.entry slowerContext shifted (by decide +kernel)

theorem shifted_window : shiftedEntry.block.groups.map (·.reservation) =
    [⟨2700, 3700, SingleGateCall.profile⟩] := by decide +kernel

theorem recursive_context_refused :
    ({shifted with active := ["pulse"]}.admitted context) = false := by decide +kernel

theorem unbound_time_refused :
    ({shifted with time := ⟨.var "missing", .ns⟩}.admitted context) = false := by decide +kernel

theorem overlong_gate_refused : ¬ (1100 ≤ context.span) := by decide +kernel

#verify_clean caller
#verify_clean admitted
#verify_clean vm_from_family
#verify_clean hand_observation
#verify_clean all_services
#verify_clean qubit_bound
#verify_clean source_exact
#verify_clean ancilla_work
#verify_clean every_schedule_lower
#verify_clean insufficient_ancilla_bandwidth_refused
#verify_clean shiftedEntry
#verify_clean shifted_window
#verify_clean recursive_context_refused
#verify_clean unbound_time_refused
#verify_clean overlong_gate_refused
end FormalRV.Examples.GadgetServices.TimedParametricLoop
