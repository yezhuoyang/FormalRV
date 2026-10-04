import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Services.ReservationAdmission

/-! Clock transport for the canonical reservation checker. Kept independent of
guarded semantic-path proofs so ordinary source resource composition stays small. -/
namespace FormalRV.QParamSpecSys.ReservationAdmissionClock
open FormalRV.System.SysProg GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint}

theorem fits (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (capacity : MachineContract.Axis → Nat) :
    ReservationAdmission.fits (items.map (ClockTranslation.group delta)) capacity =
      ReservationAdmission.fits items capacity := by
  simp only [ReservationAdmission.fits, List.all_map]
  change items.all (fun anchor ↦ MachineContract.Axis.all.all (fun axis ↦
    decide (load (items.map (ClockTranslation.group delta)) axis
      (anchor.reservation.startNs + delta) ≤ capacity axis))) = _
  simp only [ClockTranslation.reserved_load]

theorem parent_fits (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (parent : Reservation) :
    ReservationAdmission.parentFits (items.map (ClockTranslation.group delta))
      (ClockTranslation.reservation delta parent) =
        ReservationAdmission.parentFits items parent := by
  simp only [ReservationAdmission.parentFits, fits, ClockTranslation.reservation,
    ClockTranslation.group, List.all_map, Function.comp_def, Nat.add_le_add_iff_right]

#verify_clean fits
#verify_clean parent_fits
end FormalRV.QParamSpecSys.ReservationAdmissionClock
