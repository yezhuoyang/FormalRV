import FormalRV.Examples.CallStorage.IdentityContractProofs
import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly
import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds
import FormalRV.QParamSpecSys.LowerBounds.PersistentFootprint

/-! Reconstruct a complete loop caller from two instances of one proved local implementation.
The target callee lifetime and opaque-memory checkers are not run by this construction.
The independently admitted target file is retained as a cross-check of the whole result.
-/
namespace FormalRV.Examples.CallStorage.ReboundPairProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize SourceServices
open CallContractAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/rebound_pair.sysprog"

def original : LocalProof returned_magic.timing returned_magic.program.env
    returned_magic.specFields "produceMagic" 0 6000 returned_magic.sourceCall.ops
    (returned_magic.sourceCall.ops.map CallMemory.Action.primitive) where
  storage := returned_magic.storage
  memory := IdentityContractProofs.originalMemory
  memoryBound := by decide +kernel
  physicalBound := by decide +kernel
  returns := by decide +kernel

def template := original.withFields specFields (by decide +kernel) (by decide +kernel)

def gadget := (program.gadgets.find? (fun g ↦ g.name == "produceMagic")).get (by decide +kernel)
def arguments : List FormalRV.QEC.Parametric.IdxExpr := [.add (.lit 40) (.mul (.lit 3) (.var "i"))]
def locals (index : Fin 2) : Bindings := [("i", index.val)]

def relocation (index : Fin 2) : IdentityTransport.Renaming := .ofIndices
  (fun reg address ↦ address + if reg = .anc then 40 + 3 * index.val else 0)
  (fun _ address ↦ address)
  (fun _ _ _ equal ↦ Nat.add_right_cancel equal) (fun _ _ _ equal ↦ equal)

def child (index : Fin 2) := (SourceServices.compile timing program.gadgets program.witness
  specFields (VerifiedResources.factoryDemand factories) 8
  (SourceCompletion.arguments program.witness (locals index) gadget arguments)
  ["produceMagic"] 0 gadget.body).get (by fin_cases index <;> decide +kernel)

theorem instruction_images (index : Fin 2) :
    List.Forall₂
      (IdentityTransport.OpImage (relocation index) returned_magic.program.env program.env)
      returned_magic.sourceCall.ops
      ((child index).groups.flatMap GadgetServices.CertifiedGroup.ops) :=
  by fin_cases index <;> decide +kernel

theorem action_images (index : Fin 2) :
    List.Forall₂ (IdentityTransport.ActionImage (relocation index)
      returned_magic.program.env program.env)
      (returned_magic.sourceCall.ops.map CallMemory.Action.primitive) (child index).actions :=
  by fin_cases index <;> decide +kernel

def localProof (index : Fin 2) := template.rebind (relocation index)
  (instruction_images index) (action_images index)

def rebuiltCall (index : Fin 2) := (CallContractAssembly.closeBody
  (locals := locals index) (active := []) (offset := 0) (name := "produceMagic")
  (args := arguments) (time := ⟨.lit 0, .ns⟩) (gadget := gadget)
  (by decide +kernel) (by decide +kernel) (by fin_cases index <;> decide +kernel)
  (child index) (localProof index)).get (by fin_cases index <;> decide +kernel)

def entry (index : Fin 2) := CallProofRegistry.Entry.ofBlock (rebuiltCall index)

def family : CallProofFamilies.Family timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) where
  Parameters := Fin 2
  recognize key := if key = (entry 0).key then some 0 else
    if key = (entry 1).key then some 1 else none
  admitted _ := true
  entry index _ := entry index

theorem instance_reused (index : Fin 2) (fuel : Nat) :
    SourceServices.compileUsing timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) family.regions (fuel + 1)
      (entry index).key.locals (entry index).key.active (entry index).key.offset
      (entry index).key.program = some (entry index).block :=
  family.assemble index rfl (by
    dsimp only [family]
    fin_cases index <;> decide +kernel) fuel

def caller := (SourceServices.compileUsing timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) family.regions 8 [] [] 0 program.body).get
    (by decide +kernel)

def admitted := (SourceServices.certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

theorem exact_caller : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem caller_peak : admitted.memory.final.peak ≤ 6 := admitted.memoryBudget

theorem observed : TextResourceAudit.ScheduledMatches certificate 6 6000 := by decide +kernel

def vm_from_reused : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem deficient_qubits_refused :
    (SourceServices.certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with qubits := 5} program caller).isNone := by decide +kernel

theorem deficient_decoders_refused :
    (SourceServices.certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with decoders := 1} program caller).isNone := by decide +kernel

theorem deficient_ancilla_bandwidth_refused :
    (SourceServices.certifyBlock timing (VerifiedResources.factoryDemand factories) specFields
      {supply with ancillaQubitsPerUs := 1} program caller).isNone := by decide +kernel

def retimed (first second : Nat) (cleanup : SysProg) : FormalRV.QParamSys.Parser.SysFile :=
  {program with
    body := .seq (.call "produceMagic" [.lit 40] ⟨.lit first, .ns⟩)
      (.seq (.call "produceMagic" [.lit 43] ⟨.lit second, .ns⟩) cleanup)}

/-- Arbitrary call start times and cleanup cannot beat the fixed opaque gadget contract.
This bound does not assert optimality among different implementations of the gadget. -/
theorem every_call_schedule_lower (first second deadline : Nat) (cleanup : SysProg)
    (candidate : SourceCompletion.Certificate timing specFields
      (retimed first second cleanup) deadline) : 6000 ≤ deadline := by
  have found : program.gadgets.find? (fun g ↦ g.name == "produceMagic") = some gadget :=
    by decide +kernel
  have event := SourceCompletion.Event.left
    (b := .seq (.call "produceMagic" [.lit 43] ⟨.lit second, .ns⟩) cleanup)
    (SourceCompletion.Event.callReturn (timing := timing) (globals := program.witness)
      (locals := []) (offset := 0) (args := [.lit 40])
      (time := ⟨.lit first, .ns⟩) found)
  have bound := candidate.all_events_finish event
  change 0 + first + 6000 ≤ deadline at bound
  omega

/-- Preparation and production share the first returned output, independent of printed times. -/
def preparation_path : SourceScheduleBounds.Path program.env certificate.execution.raw
    [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩] :=
  .cons ⟨by decide +kernel, (.anc, 40), by decide +kernel, by decide +kernel⟩ (.single _)

/-- Every legal source-stream retiming pays preparation plus production, even if call spans
are changed. Other instruction orders and all starting times may vary. -/
theorem every_legal_retiming_lower
    (schedule : SourceScheduleBounds.Retiming program.env certificate.execution.raw)
    {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing program.env schedule.ops before = some after) :
    6000 ≤ TextResourceAudit.completionNs timing program.env schedule.ops := by
  have bound := SourceScheduleBounds.path_lower schedule legal preparation_path
  have cost : SourceScheduleBounds.cost timing program.env certificate.execution.raw
      [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩] = 6000 := by decide +kernel
  simpa only [cost] using bound

/-- Scheduling the factories sequentially can reduce the concrete peak of six, but every
admitted retiming still needs one output and two workspace qubits simultaneously. -/
theorem every_schedule_qubit_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions certificate.execution.raw candidate.ops) :
    3 ≤ candidate.ledger.peak := by
  have bound := PersistentFootprint.every_schedule_floor [] candidate same
    (by simp) (by simp) (certificate.execution.raw.get ⟨1, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)
  change 3 ≤ candidate.ledger.peak at bound
  exact bound

#verify_clean original
#verify_clean template
#verify_clean instruction_images
#verify_clean action_images
#verify_clean localProof
#verify_clean rebuiltCall
#verify_clean instance_reused
#verify_clean admitted
#verify_clean exact_caller
#verify_clean all_services
#verify_clean caller_peak
#verify_clean observed
#verify_clean vm_from_reused
#verify_clean deficient_qubits_refused
#verify_clean deficient_decoders_refused
#verify_clean deficient_ancilla_bandwidth_refused
#verify_clean every_call_schedule_lower
#verify_clean preparation_path
#verify_clean every_legal_retiming_lower
#verify_clean every_schedule_qubit_lower
end FormalRV.Examples.CallStorage.ReboundPairProofs

namespace FormalRV.Examples.CallStorage.ReboundPairSequentialProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/rebound_pair_sequential.sysprog"

theorem same_work : ProgramResourceBounds.SameInstructions
    ReboundPairProofs.certificate.execution.raw certificate.execution.region.ops := by
  unfold ProgramResourceBounds.SameInstructions
  decide +kernel

theorem observed : TextResourceAudit.ScheduledMatches certificate 3 12000 := by decide +kernel

#verify_clean same_work
#verify_clean observed
end FormalRV.Examples.CallStorage.ReboundPairSequentialProofs
