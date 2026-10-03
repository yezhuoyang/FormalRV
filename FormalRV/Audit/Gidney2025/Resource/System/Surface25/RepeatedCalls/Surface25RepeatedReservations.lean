import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedBlocks
import FormalRV.QParamSpecSys.PrimitiveReservationTransport
import FormalRV.QParamSpecSys.ReservationComposition

/-! All six whole-call service capacities for the actual mixed extraction/decoder caller.
The extraction reserves its full declared profile through return. Its following decoder
occupies a separate 10000 ns interval, including the traffic from all 624 syndrome bits. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedReservations
open FormalRV.System.SysProg FormalRV.QParamSpecSys GadgetServices MachineContract
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file decodeOp)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def decoderProfile : Profile := ⟨0, 0, 1, 63, 0, 0⟩

theorem decoder_seed : PrimitiveServiceGroups.reservation timing program.env
    (VerifiedResources.factoryDemand factories) Surface25Protocol.decoder =
    ⟨202175, 212175, decoderProfile⟩ := by decide +kernel

noncomputable def head (i : Nat) : CertifiedGroup timing program.env
    (VerifiedResources.factoryDemand factories) :=
  ⟨Surface25RepeatedCall.parent i, Surface25RepeatedSource.localOps i,
    Surface25RepeatedCall.services i⟩

def tail (i : Nat) : CertifiedGroup timing program.env
    (VerifiedResources.factoryDemand factories) :=
  PrimitiveServiceGroups.group timing program.env (VerifiedResources.factoryDemand factories)
    (decodeOp i)

theorem tail_reservation (i : Nat) : (tail i).reservation =
    ⟨212175 * i + 202175, 212175 * i + 212175, decoderProfile⟩ := by
  change PrimitiveServiceGroups.reservation timing program.env
    (VerifiedResources.factoryDemand factories) (decodeOp i) = _
  rw [← PrimitiveReservationTransport.normalized, Surface25SourceNormalization.decoder,
    PrimitiveReservationTransport.clock,
    PrimitiveReservationTransport.image
      (RegisterOffset.image program.env (Surface25RepeatedProtocol.quantum i)
        (Surface25RepeatedProtocol.classical i) Surface25Protocol.decoder), decoder_seed]
  simp only [ClockTranslation.reservation, Nat.add_comm]

theorem body_groups (i : Nat) : (Surface25RepeatedBlocks.body i).groups = [head i, tail i] := rfl

theorem body_ordered (i : Nat) : (Surface25RepeatedBlocks.body i).groups.Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  rw [body_groups]
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_singleton _ _⟩
  intro item member
  obtain rfl := List.mem_singleton.mp member
  rw [tail_reservation]
  exact Nat.le_refl _

theorem body_budget (i : Nat) (axis : Axis) :
    ∀ group ∈ (Surface25RepeatedBlocks.body i).groups,
      group.reservation.profile.capacity axis ≤ capacity supply axis := by
  rw [body_groups]
  intro group member
  rcases List.mem_cons.mp member with rfl | member
  · change Surface25LocalServices.profile.capacity axis ≤ capacity supply axis
    cases axis <;> decide +kernel
  · obtain rfl := List.mem_singleton.mp member
    rw [tail_reservation]
    change decoderProfile.capacity axis ≤ capacity supply axis
    cases axis <;> decide +kernel

def envelope (i : Nat) : Reservation :=
  ⟨212175 * i, 212175 * i + 212175, Surface25RepeatedServices.profile⟩

theorem local_envelope (i : Nat) : ReservationAdmission.parentFits
    (Surface25RepeatedBlocks.body i).groups (envelope i) = true := by
  apply SymbolicCallContract.parentFits_of_bound
  · exact Nat.le_add_right _ _
  · intro group member
    rw [body_groups] at member
    rcases List.mem_cons.mp member with rfl | member
    · change 212175 * i ≤ 212175 * i ∧ 212175 * i + 202175 ≤ 212175 * i + 212175
      omega
    · obtain rfl := List.mem_singleton.mp member
      rw [tail_reservation]
      change 212175 * i ≤ 212175 * i + 202175 ∧
        212175 * i + 212175 ≤ 212175 * i + 212175
      omega
  · intro axis time
    change _ ≤ Surface25RepeatedServices.profile.capacity axis
    rw [Surface25RepeatedServices.profile_capacity]
    exact sequential_load_bound _ (body_ordered i) axis time _ (body_budget i axis)

noncomputable def outer (i : Nat) : CertifiedGroup timing program.env
    (VerifiedResources.factoryDemand factories) :=
  ReservationAdmission.composed (Surface25RepeatedBlocks.body i).groups (envelope i)
    (local_envelope i)

theorem ordered (n : Nat) : ((List.range n).map outer).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  apply IterationResources.ordered_groups
  intro i j earlier _
  change 212175 * i + 212175 ≤ 212175 * j
  omega

theorem all_times (n : Nat) (axis : Axis) (time : Nat) :
    GadgetServices.load (Surface25RepeatedBlocks.caller n).groups axis time ≤
      capacity supply axis := by
  rw [Surface25RepeatedBlocks.groups]
  apply (ReservationComposition.load_bound (fun i ↦ (Surface25RepeatedBlocks.body i).groups)
    envelope local_envelope (List.range n) axis time).trans
  apply sequential_load_bound _ (ordered n) axis time (capacity supply axis)
  intro group member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact (Surface25RepeatedServices.profile_capacity axis).le

theorem admitted (n : Nat) : ReservationAdmission.fits (Surface25RepeatedBlocks.caller n).groups
    (capacity supply) = true := SymbolicCallContract.fits_of_bound _ _ (all_times n)

theorem parsed_admitted : ReservationAdmission.fits Surface25RepeatedBlocks.parsed.groups
    (capacity supply) = true := admitted 21

#verify_clean decoder_seed
#verify_clean tail_reservation
#verify_clean body_groups
#verify_clean body_ordered
#verify_clean body_budget
#verify_clean local_envelope
#verify_clean ordered
#verify_clean all_times
#verify_clean admitted
#verify_clean parsed_admitted
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedReservations
