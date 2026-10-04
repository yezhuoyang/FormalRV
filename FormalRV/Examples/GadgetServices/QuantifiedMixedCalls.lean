import FormalRV.QParamSpecSys.CallContracts.SingleGateContractFamily
import FormalRV.Examples.GadgetServices.TimedParametricLoop
import FormalRV.Examples.CallMemory.PulseFamily

/-! Exercise contract synthesis on an actual mixed loop and prove symbolic admission for
work/time-changing batches. Full VM admission below covers the concrete mixed text; the
arbitrary-count batch theorem is specifically its service-contract component.
-/
namespace FormalRV.Examples.GadgetServices.QuantifiedMixedCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
open TimedParametricLoop
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def caller := (QuantifiedCallSynthesis.assemble [SingleGateContractFamily.family context]
  (fun _ _ _ _ ↦ none) 5 [] [] 0 program.body).get (by decide +kernel)

def admission := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def complete : VMResources.Certificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem peak : max complete.physical.execution.region.ledger.peak
    complete.source.services.memory.final.peak ≤ 2 := complete.qubits

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admission.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

theorem missing_family_refused :
    (QuantifiedCallSynthesis.assemble [] (fun _ _ _ _ ↦ none)
      (timing := timing) (gadgets := program.gadgets) (globals := program.witness)
      (fields := specFields) (extra := VerifiedResources.factoryDemand factories)
      5 [] [] 0 program.body).isNone := by decide +kernel

theorem unbound_argument_refused :
    (QuantifiedCallSynthesis.assemble [SingleGateContractFamily.family context]
      (fun _ _ _ _ ↦ none) 5 [] [] 0
      (.call "pulse" [.var "missing"] ⟨.lit 0, .ns⟩)).isNone := by decide +kernel

theorem recursive_context_refused :
    (QuantifiedCallSynthesis.assemble [SingleGateContractFamily.family context]
      (fun _ _ _ _ ↦ none) 5 [] ["pulse"] 0
      (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩)).isNone := by decide +kernel

namespace Batch
open FormalRV.Examples.CallMemory.PulseFamily

def parent (n epoch : Nat) : GadgetServices.Reservation :=
  ⟨epoch, epoch + n * 100, SingleGateCall.profile⟩

/-- The amount of work and the occupied parent interval vary with n, for every natural n. -/
theorem admitted (n epoch : Nat) :
    ReservationAdmission.parentFits ((List.range n).map (group n epoch))
      (parent n epoch) = true := by
  apply SymbolicCallContract.parentFits_iterations
  · simp [parent]
  · intro i hi
    change epoch ≤ i * 100 + epoch ∧ i * 100 + epoch + 100 ≤ epoch + n * 100
    omega
  · intro i j hij _
    change i * 100 + epoch + 100 ≤ j * 100 + epoch
    omega
  · intro i _ axis
    exact Nat.le_refl _

def certified (n epoch : Nat) := ReservationAdmission.composed
  ((List.range n).map (group n epoch)) (parent n epoch) (admitted n epoch)

theorem exact_ops (n epoch : Nat) : (certified n epoch).ops = trace n epoch := by
  simp only [certified, ReservationAdmission.composed, GadgetServices.composeWithin,
    GadgetServices.compose, List.flatMap_map]
  rfl

theorem changing_work (n epoch : Nat) :
    ProgramResourceBounds.work FormalRV.Examples.CallMemory.PulseFamily.timing
      (point n epoch).env [] .gates (certified n epoch).ops =
      n * 100 := by rw [exact_ops]; exact work_family n epoch

theorem million_admitted :
    ReservationAdmission.parentFits ((List.range 1000000).map (group 1000000 700))
      (parent 1000000 700) = true := admitted _ _

#verify_clean admitted
#verify_clean changing_work
#verify_clean million_admitted
end Batch

#verify_clean complete
#verify_clean peak
#verify_clean every_service
#verify_clean missing_family_refused
#verify_clean unbound_argument_refused
#verify_clean recursive_context_refused
end FormalRV.Examples.GadgetServices.QuantifiedMixedCalls
