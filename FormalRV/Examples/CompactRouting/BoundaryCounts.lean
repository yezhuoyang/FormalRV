import FormalRV.Examples.CompactRouting.SourceLink
import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryIterations
import FormalRV.QParamSpecSys.Guarded.ClosedReservationIterations

/-! Every repetition retains complete opaque call frames, even when caller gates overlap
the helper. The one-iteration memory certificates come from the already admitted source blocks.
The resulting canonical memory proof is separate from source contract assembly across all counts.
-/
namespace FormalRV.Examples.CompactRouting.BoundaryCounts
open QParamSpecSys FormalRV.System.SysProg AllCounts
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def actions (limited : Bool) : List CallMemory.Action := if limited then
  OpaqueRouting.routing_capacity.source_services.block.actions
  else OpaqueRouting.routing_parallel.source_services.block.actions

def saved (limited : Bool) : CallMemory.Certificate timing env (actions limited) inputs := by
  cases limited
  · exact OpaqueRouting.routing_parallel.source_services.memory
  · exact OpaqueRouting.routing_capacity.source_services.memory

theorem returned (limited : Bool) :
    ClosedCallMemoryEpoch.Boundary inputs (period limited) 4 (saved limited).final := by
  cases limited <;> exact ⟨by constructor <;> decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem deadline (limited : Bool) :
    ∀ item ∈ CallMemory.unsorted (actions limited), item.time env ≤ period limited := by
  cases limited <;> decide +kernel

def repeated (limited : Bool) (n : Nat) : List CallMemory.Action :=
  CallMemoryIterations.actions
    (ClosedCallMemoryIterations.body env (period limited) (actions limited)) n

theorem memory (limited : Bool) (n : Nat) :
    ∃ checked : CallMemory.Certificate timing env (repeated limited n) inputs,
      ClosedCallMemoryEpoch.Boundary inputs (n * period limited) 4 checked.final ∧
      checked.final.peak = 4 := by
  obtain ⟨checked, finished⟩ :=
    ClosedCallMemoryIterations.certificate (saved limited) (returned limited) (deadline limited) n
  exact ⟨checked, finished, Nat.le_antisymm finished.peak finished.sane⟩

def history : CallMemory.State :=
  ⟨⟨inputs.map (fun key ↦ ⟨key, 137⟩), 17, 137⟩, [], 29⟩

theorem history_boundary : ClosedCallMemoryEpoch.Boundary inputs 137 29 history := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem history_peak (limited : Bool) :
    (CallMemory.run timing env
      (ClosedCallMemoryEpoch.events env 17 137 (actions limited)) history).map
      (fun after ↦ (after.outside.peak, after.peak)) = some (17, 29) := by
  cases limited <;> decide +kernel

theorem boundary_gate_control :
    CallMemory.certify timing env
      (CallMemoryIterations.actions
        (ClosedCallMemoryIterations.body env 1199 (actions false)) 2) inputs = none := by
  decide +kernel

def children (limited : Bool) :
    List (GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])) :=
  if limited then OpaqueRouting.routing_capacity.source_services.block.groups
  else OpaqueRouting.routing_parallel.source_services.block.groups

theorem child_envelope (limited : Bool) : ReservationAdmission.parentFits (children limited)
    (AllCounts.group limited).reservation = true := by
  cases limited <;> decide +kernel

theorem services (limited : Bool) (n : Nat) :
    ReservationAdmission.fits
      (ClosedReservationIterations.groups (children limited) (period limited) n)
      (MachineContract.capacity (supply limited)) = true := by
  exact ClosedReservationIterations.fits (children limited) (AllCounts.group limited).reservation
    (child_envelope limited) (period limited) ⟨rfl, rfl⟩ (supply limited)
    (by intro axis; cases limited <;> cases axis <;> decide +kernel) n

#verify_clean saved
#verify_clean returned
#verify_clean deadline
#verify_clean memory
#verify_clean history_boundary
#verify_clean history_peak
#verify_clean boundary_gate_control
#verify_clean child_envelope
#verify_clean services

end FormalRV.Examples.CompactRouting.BoundaryCounts
