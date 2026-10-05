import FormalRV.Examples.GuardedInstrument.MultiportPrivateCalls
import FormalRV.QParamSpecSys.Services.ServiceSweepAdmission

/-! The sweep also checks real opaque call reservations. The source fixture already has its
complete resource/protocol/SSA certificate and independent VM controls. Its four calls reserve
two gate slots and up to three ancilla bandwidth units for each full 2000 ns call window. -/
namespace FormalRV.Examples.ScalableResourceBounds.ServiceSweepCalls
open FormalRV.QParamSpecSys MachineContract GadgetServices ServiceSweepAdmission
open FormalRV.Examples.GuardedInstrument.MultiportPrivateCalls
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem caller_accepted : caller source_services.block.groups (capacity supply) = true := by
  decide +kernel

theorem one_gate_refused : caller source_services.block.groups
    (capacity { supply with gates := 1 }) = false := by decide +kernel

theorem two_ancilla_units_refused : caller source_services.block.groups
    (capacity { supply with ancillaQubitsPerUs := 2 }) = false := by decide +kernel

def enclosing : Reservation := ⟨17, 8017,
  ⟨supply.gates, supply.factories, supply.decoders, supply.classicalBitsPerUs,
    supply.routedQubitsPerUs, supply.ancillaQubitsPerUs⟩⟩

theorem parent_accepted : parent source_services.block.groups enclosing = true := by decide +kernel

theorem early_return_refused :
    parent source_services.block.groups { enclosing with finishNs := 8016 } = false := by
  decide +kernel

def firstCall := source_services.block.groups.get ⟨0, by decide +kernel⟩

theorem gadget_accepted : gadget timing program.env (VerifiedResources.factoryDemand factories)
    firstCall.reservation firstCall.ops = true := by decide +kernel

theorem same_canonical_caller : ReservationAdmission.fits source_services.block.groups
    (capacity supply) = true := by
  rw [← caller_eq]
  exact caller_accepted

#verify_clean caller_accepted
#verify_clean one_gate_refused
#verify_clean two_ancilla_units_refused
#verify_clean parent_accepted
#verify_clean early_return_refused
#verify_clean gadget_accepted
#verify_clean same_canonical_caller
end FormalRV.Examples.ScalableResourceBounds.ServiceSweepCalls
