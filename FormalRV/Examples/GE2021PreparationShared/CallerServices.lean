import FormalRV.Examples.GE2021PreparationShared.CallerSource
import FormalRV.QParamSpecSys.SourceAssembly.SourceReservationProjection

/-! All caller service axes are admitted from six compact reservations. The same
proof binds the saved child service certificates to the actual parsed caller. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerServices
open FormalRV.System.SysProg QParamSpecSys GadgetServices MachineContract
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

def preparation : Profile := ⟨96, 0, 12, 192, 12, 20⟩
def gateProfile : Profile := ⟨1, 0, 0, 0, 0, 0⟩
def zeroProfile : Profile := ⟨0, 0, 0, 0, 0, 0⟩

def reservations : List Reservation :=
  [⟨7, 11396327, preparation⟩,
    ⟨11396327, 11396367, gateProfile⟩,
    ⟨11396367, 11396367, zeroProfile⟩,
    ⟨11396367, 22792687, preparation⟩,
    ⟨22792687, 22792727, gateProfile⟩,
    ⟨22792727, 22792727, zeroProfile⟩]

theorem exact_reservations :
    CallerSource.block.groups.map CertifiedGroup.reservation = reservations := rfl

theorem admitted :
    ReservationAdmission.fits CallerSource.block.groups (capacity Input.supply) = true := by
  rw [← SourceReservationProjection.fits_eq _ _ exact_reservations]
  decide +kernel

theorem all_axes (axis : Axis) (time : Nat) :
    load CallerSource.block.groups axis time ≤ capacity Input.supply axis :=
  ReservationAdmission.fits_sound admitted axis time

/-- The abstraction's whole-call decoder reservation is sensitive to machine capacity. -/
theorem insufficient_decoders :
    SourceReservationProjection.fits reservations
      (capacity {Input.supply with decoders := 11}) = false := by decide +kernel

#verify_clean exact_reservations
#verify_clean admitted
#verify_clean all_axes
#verify_clean insufficient_decoders
end FormalRV.Examples.GE2021PreparationShared.CallerServices
