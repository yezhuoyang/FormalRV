import FormalRV.QParamSpecSys.CallContracts.SingleGateContractFamily
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.PersistentFootprint

/-! A concrete full VM certificate for variable-length mixed batches inside a wrapper.
Leaf contracts use quantified synthesis. Finite parent construction uses the existing
composite checker; a universal parent memory/protocol theorem is not claimed here.
-/
namespace FormalRV.Examples.GadgetServices.QuantifiedNested
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/quantified_nested.sysprog"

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

def leafFamilies := [SingleGateContractFamily.family context]

def supplied := QuantifiedCallSynthesis.regions leafFamilies
  (QuantifiedCallSynthesis.assemble leafFamilies (fun _ _ _ _ ↦ none) 3)

def caller := (CompositeCall.assemble supplied 10 [] [] 0 program.body).get (by decide +kernel)

def admission := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 5700 := by
  decide +kernel

theorem peak : max complete.physical.execution.region.ledger.peak
    complete.source.services.memory.final.peak ≤ 2 := complete.qubits

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admission.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

theorem ancilla_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  decide +kernel

theorem no_live_private_memory : complete.physical.execution.region.ledger.live.map
    Lifetimes.Lease.key = [(.data, 0)] := by decide +kernel

theorem work : ProgramResourceBounds.work timing program.env [] .ancilla raw = 5000 := by
  decide +kernel

theorem every_schedule_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    5000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor raw candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at floor
  change 5000 ≤ 1 * _ at floor
  simpa using floor

theorem every_schedule_qubits {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak := by
  have floor := PersistentFootprint.every_schedule_floor (VerifiedResources.dataInputs 1)
    candidate same (List.Subset.refl _) (by decide +kernel)
    (raw.get ⟨0, by decide +kernel⟩) (by decide +kernel) (by decide +kernel)
  exact floor

#verify_clean complete
#verify_clean hand_observation
#verify_clean peak
#verify_clean every_service
#verify_clean ancilla_ssa
#verify_clean no_live_private_memory
#verify_clean every_schedule_lower
#verify_clean every_schedule_qubits
end FormalRV.Examples.GadgetServices.QuantifiedNested
