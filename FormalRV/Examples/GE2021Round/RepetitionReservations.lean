import FormalRV.Examples.GE2021Round.RepetitionBlocks
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveReservationTransport
import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-! Source-bound reservations inherit the already proved six-axis physical service family.
The entire extraction profile stays reserved through its call return. -/
namespace FormalRV.Examples.GE2021Round.RepetitionReservations
open FormalRV.System.SysProg QParamSpecSys GadgetServices MachineContract Resource
open RepetitionSource (file decodeOp)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem payload_reservation (env : String → Nat) (op : SysOp) :
    PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand [])
      (PayloadNormalization.operation env op) =
    PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand []) op := by
  simp only [PrimitiveServiceGroups.reservation, SourceServices.instructionProfile,
    PayloadNormalization.start, PayloadNormalization.hold, PayloadNormalization.weight]

theorem tail_reservation (n : Nat) : ((RepetitionBlocks.tailBlock n).groups.map
    CertifiedGroup.reservation) = [(RepetitionServices.decoderGroup n).reservation] := by
  change [PrimitiveServiceGroups.reservation timing (file n).env
    (VerifiedResources.factoryDemand []) (decodeOp n)] = _
  rw [PrimitiveReservationTransport.image
    (ClosedOperationEnvironment.image program.env (file n).env (decodeOp n)
      (List.all_eq_true.mp (RepetitionSource.closed n) _
        (List.mem_append_right _ (List.mem_singleton_self _))))]
  rw [← PrimitiveReservationTransport.normalized, ← payload_reservation,
    RepetitionSource.decoder_normalized]
  rfl

theorem same_reservations (n : Nat) : (RepetitionBlocks.caller n).groups.map
    CertifiedGroup.reservation = (RepetitionServices.groups n).map CertifiedGroup.reservation := by
  change ((RepetitionBlocks.calls n).groups ++ (RepetitionBlocks.tailBlock n).groups).map _ = _
  rw [List.map_append, RepetitionBlocks.call_groups, List.map_flatMap, tail_reservation]
  simp only [RepetitionCall.one_reservation, ← List.map_eq_flatMap, RepetitionServices.groups,
    List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  apply List.map_congr_left
  intro i _
  change (⟨353800 * i, 353800 * i + 353800, LeafServices.profile⟩ : Reservation) =
    ⟨0 + 353800 * i, 353800 + 353800 * i, LeafServices.profile⟩
  simp only [Nat.zero_add, Nat.add_comm]

theorem all_times (n : Nat) (positive : 0 < n) (axis : Axis) (time : Nat) :
    GadgetServices.load (RepetitionBlocks.caller n).groups axis time ≤ capacity supply axis := by
  have same := congrArg (fun reservations : List Reservation ↦
    (reservations.map (fun r ↦ r.load axis time)).sum)
    (same_reservations n)
  simp only [List.map_map, Function.comp_def] at same
  change GadgetServices.load _ axis time = GadgetServices.load _ axis time at same
  rw [same]
  exact RepetitionServices.reserved n positive axis time

theorem admitted (n : Nat) (positive : 0 < n) :
    ReservationAdmission.fits (RepetitionBlocks.caller n).groups (capacity supply) = true :=
  SymbolicCallContract.fits_of_bound _ _ (all_times n positive)

#verify_clean payload_reservation
#verify_clean tail_reservation
#verify_clean same_reservations
#verify_clean all_times
#verify_clean admitted
end FormalRV.Examples.GE2021Round.RepetitionReservations
