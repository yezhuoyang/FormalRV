import FormalRV.QParamSpecSys.Composition.ClockTranslation
import FormalRV.QParamSpecSys.Services.GadgetServices

/-! Time translation preserves all canonical service weights, including factory traffic.
No bandwidth is rescaled: only the absolute position of each occupied interval changes.
-/
namespace FormalRV.QParamSpecSys.ClockTranslation
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem weight_shift (timing : SysParams) (env : String → Nat) (delta : Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis) (op : SysOp) :
    weight timing env axis (operation env delta op) (VerifiedResources.factoryDemand factories) =
      weight timing env axis op (VerifiedResources.factoryDemand factories) := by
  cases axis <;> rfl

theorem load_shift (timing : SysParams) (env : String → Nat) (delta : Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis)
    (ops : List SysOp) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env (ops.map (operation env delta))) (time + delta) =
    Laws.loadAt (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env ops) time := by
  have finish (start hold : Nat) : start + delta + hold = (start + hold) + delta := by omega
  simp [Laws.loadAt, traceWindows, List.filter_map, List.map_map, Function.comp_def,
    Laws.covers, operation, Time.toNs, nexpr_eval,
    finish, weight, VerifiedResources.factoryDemand, wGate, wMagicAt, wDecodeAt,
    wMagic, preparedQubits]

theorem peak_shift (timing : SysParams) (env : String → Nat) (delta : Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis) (ops : List SysOp) :
    Laws.peakSpec (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env (ops.map (operation env delta))) =
    Laws.peakSpec (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env ops) := by
  unfold Laws.peakSpec
  congr 1
  simp only [traceWindows, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op _
  simpa only [traceWindows, List.map_map, Function.comp_def] using
    load_shift timing env delta factories axis ops (op.startAt.toNs env)

def reservation (delta : Nat) (item : Reservation) : Reservation :=
  ⟨item.startNs + delta, item.finishNs + delta, item.profile⟩

theorem check_shift (timing : SysParams) (env : String → Nat) (delta : Nat)
    (factories : List VerifiedResources.FactoryFootprint) (item : Reservation) (ops : List SysOp) :
    GadgetServices.check timing env (VerifiedResources.factoryDemand factories)
      (reservation delta item) (ops.map (operation env delta)) =
    GadgetServices.check timing env (VerifiedResources.factoryDemand factories) item ops := by
  have finish (start hold : Nat) : start + delta + hold = (start + hold) + delta := by omega
  simp only [GadgetServices.check, peak_shift]
  apply Bool.eq_iff_iff.mpr
  simp [reservation, traceWindows,
    List.all_map, Function.comp_def, List.all_eq_true, operation,
    Time.toNs, nexpr_eval, finish]

/-- An arbitrary composite service proof is translated without rechecking its operations. -/
def group {timing : SysParams} {env : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} (delta : Nat)
    (item : CertifiedGroup timing env (VerifiedResources.factoryDemand factories)) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand factories) :=
  ⟨reservation delta item.reservation, item.ops.map (operation env delta), by
    rw [check_shift]; exact item.accepted⟩

@[simp] theorem reservation_load (delta time : Nat) (item : Reservation) (axis : Axis) :
    (reservation delta item).load axis (time + delta) = item.load axis time := by
  simp [reservation, Reservation.load]

theorem reserved_load {timing : SysParams} {env : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (axis : Axis) (time : Nat) :
    GadgetServices.load (items.map (group delta)) axis (time + delta) =
      GadgetServices.load items axis time := by
  simp [GadgetServices.load, List.map_map, Function.comp_def, group]

/-- Whole-program reservations stay admissible at every time, including before the new epoch. -/
theorem reserved_all_times {timing : SysParams} {env : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (capacity : Axis → Nat) (fits : ∀ axis time, GadgetServices.load items axis time ≤ capacity axis)
    (axis : Axis) (time : Nat) :
    GadgetServices.load (items.map (group delta)) axis time ≤ capacity axis := by
  by_cases before : time < delta
  · have zero : GadgetServices.load (items.map (group delta)) axis time = 0 := by
      unfold GadgetServices.load
      apply List.sum_eq_zero
      intro value member
      obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp inside
      simp only [group, reservation, Reservation.load]
      rw [if_neg (by omega)]
    rw [zero]
    exact Nat.zero_le _
  · have epoch : time = (time - delta) + delta := by omega
    rw [epoch, reserved_load]
    exact fits axis (time - delta)

#verify_clean reserved_all_times
#verify_clean weight_shift
#verify_clean load_shift
#verify_clean peak_shift
#verify_clean check_shift
#verify_clean group
#verify_clean reserved_load
end FormalRV.QParamSpecSys.ClockTranslation
