import FormalRV.Examples.GadgetServices.ParametricCalls

/-! The actual parallel text caller is assembled from a symbolic gadget family. Fuel two
allows the sequence and its call boundaries, but cannot inspect a gadget body. Complete
caller admission is bundled with the independently checked physical execution certificate.
-/
namespace FormalRV.Examples.GadgetServices.ParametricCaller
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

sys_certify_resources from "FormalRV/Examples/GadgetServices/parametric_calls.sysprog"

def proven := CallProofFamilies.regions [ParametricCalls.loop_family, ParametricCalls.family]

def caller := (compileUsing timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) proven 2 [] [] 0 program.body).get
    (by decide +kernel)

def admitted := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def vm_from_family : VMResources.Certificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem two_call_boundaries : caller.groups.length = 2 ∧ caller.actions.length = 2 :=
  by decide +kernel

theorem source_exact : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem qubit_bound : max vm_from_family.physical.execution.region.ledger.peak
    vm_from_family.source.services.memory.final.peak ≤ 2 := vm_from_family.qubits

theorem hand_observation : TextResourceAudit.Matches certificate 2 100 := by decide +kernel

theorem full_call_horizon :
    SourceCompletion.check timing program.gadgets program.witness specFields 4 [] [] 0
      program.body 1000 = true ∧
    SourceCompletion.check timing program.gadgets program.witness specFields 4 [] [] 0
      program.body 999 = false := by decide +kernel

def concrete_completion : SourceCompletion.Certificate timing specFields program 1000 :=
  ⟨4, full_call_horizon.1⟩

/-- Retiming preserves both call identities, arguments, and opaque spans. -/
def retimed (first second : Nat) : FormalRV.QParamSys.Parser.SysFile :=
  {program with
    body := .seq (.call "pulse" [.lit 0] ⟨.lit first, .ns⟩)
      (.call "pulse" [.lit 1] ⟨.lit second, .ns⟩)}

/-- Every retiming that completes these calls needs at least their full opaque span.
This quantifies over arbitrary starts, not just the emitted concurrent schedule. -/
theorem every_call_schedule_lower (first second deadline : Nat)
    (candidate : SourceCompletion.Certificate timing specFields (retimed first second) deadline) :
    1000 ≤ deadline := by
  have found : program.gadgets.find? (fun g ↦ g.name == "pulse") =
      some ParametricCalls.pulse := by
    change ParametricCalls.program.gadgets.find? _ = _
    rw [ParametricCalls.gadgets]
    rfl
  have event := SourceCompletion.Event.left
    (b := .call "pulse" [.lit 1] ⟨.lit second, .ns⟩)
    (SourceCompletion.Event.callReturn (timing := timing) (globals := program.witness)
      (locals := []) (offset := 0) (args := [.lit 0]) (time := ⟨.lit first, .ns⟩) found)
  have bound := candidate.all_events_finish event
  change 0 + first + 1000 ≤ deadline at bound
  omega

theorem insufficient_gates_refused :
    (certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with gates := 1} program caller).isNone := by decide +kernel

def outside : FormalRV.QParamSys.Parser.SysFile := {program with body := ParametricCalls.call 2}

theorem unallocated_identity_refused :
    (certifyBlock timing (VerifiedResources.factoryDemand factories) specFields supply
      outside (ParametricCalls.local_block 2)).isNone := by decide +kernel

def shared : FormalRV.QParamSys.Parser.SysFile :=
  {program with body := .seq (ParametricCalls.call 0) (ParametricCalls.call 0)}

def sharedCaller := (compileUsing timing shared.gadgets shared.witness specFields
  (VerifiedResources.factoryDemand factories) proven 2 [] [] 0 shared.body).get
    (by decide +kernel)

theorem shared_data_refused :
    (certifyBlock timing (VerifiedResources.factoryDemand factories) specFields supply
      shared sharedCaller).isNone := by decide +kernel

#verify_clean caller
#verify_clean admitted
#verify_clean vm_from_family
#verify_clean two_call_boundaries
#verify_clean source_exact
#verify_clean all_services
#verify_clean qubit_bound
#verify_clean hand_observation
#verify_clean full_call_horizon
#verify_clean concrete_completion
#verify_clean every_call_schedule_lower
#verify_clean insufficient_gates_refused
#verify_clean unallocated_identity_refused
#verify_clean shared_data_refused
end FormalRV.Examples.GadgetServices.ParametricCaller
