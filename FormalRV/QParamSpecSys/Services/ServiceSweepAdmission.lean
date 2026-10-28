import FormalRV.QParamSpecSys.Services.ServiceSweep
import FormalRV.QParamSpecSys.Services.ReservationAdmission

/-!
# Service sweep admission for machine, gadget and caller checks

This module shows that the service sweep discharges the machine, gadget and caller checks: `machine_eq`,
`gadget_eq`, `caller_eq` and `parent_eq`, with `reservations` and `reservations_load` for call
reservations. All six axes keep their original weights, including factory traffic and rounded quantity
and duration rates. Opaque calls reserve their complete declared windows, even when their
implementations are idle.
-/
namespace FormalRV.QParamSpecSys.ServiceSweepAdmission
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

def machine (timing : SysParams) (env : String → Nat) (supply : Supply) (peak : Nat)
    (ops : List SysOp) (extra : Axis → SysOp → Nat) : Bool :=
  ops.all (timed timing env) && decide (peak ≤ supply.qubits) &&
    Axis.all.all (fun axis ↦ ServiceSweep.check (capacity supply axis)
      (ServiceSweep.windows (weight timing env axis (extra := extra))
        (traceWindows timing env ops)))

theorem machine_eq (timing : SysParams) (env : String → Nat) (supply : Supply) (peak : Nat)
    (ops : List SysOp) (extra : Axis → SysOp → Nat) :
    machine timing env supply peak ops extra =
      MachineContract.check timing env supply peak ops extra := by
  simp only [machine, MachineContract.check, ServiceSweep.check_windows]

def gadget (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (reservation : Reservation) (ops : List SysOp) : Bool :=
  decide (reservation.startNs ≤ reservation.finishNs) &&
  (traceWindows timing env ops).all (fun window ↦ decide
    (reservation.startNs ≤ window.1 ∧ window.2.1 ≤ reservation.finishNs)) &&
  Axis.all.all (fun axis ↦ ServiceSweep.check (reservation.profile.capacity axis)
    (ServiceSweep.windows (weight timing env axis (extra := extra)) (traceWindows timing env ops)))

theorem gadget_eq (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (reservation : Reservation) (ops : List SysOp) :
    gadget timing env extra reservation ops =
      GadgetServices.check timing env extra reservation ops := by
  simp only [gadget, GadgetServices.check, ServiceSweep.check_windows]

def reservations (axis : Axis) (items : List Reservation) : List ServiceSweep.Claim :=
  items.map (fun item ↦ ⟨item.startNs, item.finishNs, item.profile.capacity axis⟩)

theorem reservations_load {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (axis : Axis) (time : Nat) :
    ServiceSweep.load (reservations axis (groups.map CertifiedGroup.reservation)) time =
      GadgetServices.load groups axis time := by
  simp only [ServiceSweep.load, reservations, GadgetServices.load, Reservation.load,
    List.map_map, Function.comp_def]

def caller {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (capacity : Axis → Nat) : Bool :=
  Axis.all.all (fun axis ↦ ServiceSweep.check (capacity axis)
    (reservations axis (groups.map CertifiedGroup.reservation)))

theorem caller_eq {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (capacity : Axis → Nat) :
    caller groups capacity = ReservationAdmission.fits groups capacity := by
  apply Bool.eq_iff_iff.mpr
  simp only [caller, List.all_eq_true, ServiceSweep.check_iff, reservations_load]
  constructor
  · intro accepted
    simp only [ReservationAdmission.fits, List.all_eq_true, decide_eq_true_eq]
    intro group _ axis member
    exact accepted axis member group.reservation.startNs
  · intro accepted axis _ time
    exact ReservationAdmission.fits_sound accepted axis time

def parent {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (reservation : Reservation) : Bool :=
  decide (reservation.startNs ≤ reservation.finishNs) &&
  groups.all (fun group ↦ decide (reservation.startNs ≤ group.reservation.startNs ∧
    group.reservation.finishNs ≤ reservation.finishNs)) &&
      caller groups reservation.profile.capacity

theorem parent_eq {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (reservation : Reservation) :
    parent groups reservation = ReservationAdmission.parentFits groups reservation := by
  simp only [parent, ReservationAdmission.parentFits, caller_eq]

#verify_clean machine_eq
#verify_clean gadget_eq
#verify_clean reservations_load
#verify_clean caller_eq
#verify_clean parent_eq
end FormalRV.QParamSpecSys.ServiceSweepAdmission
