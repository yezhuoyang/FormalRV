import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.CallContracts.SingleGateCall
import FormalRV.QParamSpecSys.CallContracts.CompositeCall

/-! Two concurrent envelopes each contain a shifted batch, a positive-period loop, and
explicit preparation/release. Only the pulse family is supplied; both parents are assembled.
-/
namespace FormalRV.Examples.GadgetServices.CompositeCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/composite_calls.sysprog"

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

def supplied := (SingleGateCall.family context).regions

def caller := (CompositeCall.assemble supplied 8 [] [] 0 program.body).get (by decide +kernel)

def admitted := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def vm_from_children : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem two_opaque_parents : caller.groups.length = 2 ∧ caller.actions.length = 2 :=
  by decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 3500 := by decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem qubit_bound : max vm_from_children.physical.execution.region.ledger.peak
    vm_from_children.source.services.memory.final.peak ≤ 4 := vm_from_children.qubits

theorem source_exact : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

def firstParent := (CompositeCall.assemble supplied 8 [] [] 0
  (.call "envelope" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩)).get (by decide +kernel)

def cached := CallProofRegistry.regions [CallProofRegistry.Entry.ofBlock firstParent]

/-- A completed composite is reused at fuel one, too small to inspect either nested body. -/
theorem parent_reused : CompositeCall.assemble cached 1 [] [] 0
    (.call "envelope" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩) = some firstParent := by
  apply CompositeCall.assemble_hit
  exact CallProofRegistry.lookup_head (CallProofRegistry.Entry.ofBlock firstParent) []

theorem insufficient_ancilla_bandwidth_refused :
    (certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with ancillaQubitsPerUs := 1} program caller).isNone := by decide +kernel

theorem whole_call_deadline :
    SourceCompletion.check timing program.gadgets program.witness specFields 8 [] [] 0
      program.body 4000 = true ∧
    SourceCompletion.check timing program.gadgets program.witness specFields 8 [] [] 0
      program.body 3999 = false := by decide +kernel

def envelope := (program.gadgets.find? (fun g ↦ g.name == "envelope")).get
  (by decide +kernel)

def retimed (first second : Nat) : FormalRV.QParamSys.Parser.SysFile :=
  {program with
    body := .seq (.call "envelope" [.lit 0, .lit 0] ⟨.lit first, .ns⟩)
      (.call "envelope" [.lit 1, .lit 3] ⟨.lit second, .ns⟩)}

/-- Every retiming of the same opaque outer calls must respect their 4,000 ns contracts. -/
theorem every_call_schedule_lower (first second deadline : Nat)
    (candidate : SourceCompletion.Certificate timing specFields (retimed first second) deadline) :
    4000 ≤ deadline := by
  have found : program.gadgets.find? (fun g ↦ g.name == "envelope") = some envelope :=
    by decide +kernel
  have event := SourceCompletion.Event.left
    (b := .call "envelope" [.lit 1, .lit 3] ⟨.lit second, .ns⟩)
    (SourceCompletion.Event.callReturn (timing := timing) (globals := program.witness)
      (locals := []) (offset := 0) (args := [.lit 0, .lit 0])
      (time := ⟨.lit first, .ns⟩) found)
  have bound := candidate.all_events_finish event
  change 0 + first + 4000 ≤ deadline at bound
  omega

def deficientFields := specFields.map (fun field ↦
  (field.1, if field.1 == "envelope_reserved_ancilla_bandwidth" then 0 else field.2))

def deficientContext : SingleGateCall.Context :=
  {context with
    fields := deficientFields
    namedProfile := by decide +kernel
    namedBudget := by decide +kernel
    namedReturn := by decide +kernel}

/-- Individually valid children cannot authorize an insufficient parent reservation. -/
theorem deficient_parent_refused :
    (CompositeCall.assemble (SingleGateCall.family deficientContext).regions 8 [] [] 0
      (.call "envelope" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩)).isNone := by decide +kernel

#verify_clean caller
#verify_clean admitted
#verify_clean vm_from_children
#verify_clean two_opaque_parents
#verify_clean hand_observation
#verify_clean all_services
#verify_clean qubit_bound
#verify_clean source_exact
#verify_clean parent_reused
#verify_clean insufficient_ancilla_bandwidth_refused
#verify_clean whole_call_deadline
#verify_clean every_call_schedule_lower
#verify_clean deficient_parent_refused
end FormalRV.Examples.GadgetServices.CompositeCalls
