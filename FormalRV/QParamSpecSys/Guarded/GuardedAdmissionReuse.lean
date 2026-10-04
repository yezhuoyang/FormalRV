import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryResources
import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment

/-! Reuse canonical opaque admission when source decoration changes proof indices only.
Exact actions retain ownership and private/returned qubits; exact reservations retain every
service axis and complete call window. Closed primitives permit an ambient-environment change.
This transports boundary admission only; a physical body still needs its own source proof.
-/
namespace FormalRV.QParamSpecSys.GuardedAdmissionReuse
open FormalRV.System.SysProg GuardedBoundaryAssembly GadgetServices
open SystemInstrumentTrace
set_option autoImplicit false

variable {timing : SysParams} {fromEnv toEnv : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {fromTrace toTrace : List Event}
  {original : Block timing fromEnv extra fromTrace} {target : Block timing toEnv extra toTrace}
  {inputs : List Lifetimes.Key} {supply : MachineContract.Supply} {bound finish : Nat}

theorem load_eq
    (reservations : target.groups.map CertifiedGroup.reservation =
      original.groups.map CertifiedGroup.reservation) (axis : MachineContract.Axis) (time : Nat) :
    load target.groups axis time = load original.groups axis time := by
  have same := congrArg (fun items : List Reservation ↦
    (items.map (fun item ↦ item.load axis time)).sum) reservations
  simpa only [load, List.map_map, Function.comp_def] using same

def admission (saved : Admission original inputs supply bound finish)
    (actions : target.actions = original.actions)
    (closed : ClosedOperationEnvironment.actionsClosed original.actions = true)
    (reservations : target.groups.map CertifiedGroup.reservation =
      original.groups.map CertifiedGroup.reservation) :
    Admission target inputs supply bound finish where
  memory := {
    final := saved.memory.final
    executed := by
      rw [actions]
      exact (ClosedOperationEnvironment.memory fromEnv toEnv saved.memory closed).executed
    uniqueInputs := saved.memory.uniqueInputs
    closed := saved.memory.closed }
  peak := saved.peak
  qubits := saved.qubits
  services := by
    apply List.all_eq_true.mpr
    intro anchor _
    apply List.all_eq_true.mpr
    intro axis _
    apply decide_eq_true
    rw [load_eq reservations]
    exact saved.services_at axis anchor.reservation.startNs
  windows := by
    have same := congrArg (fun items : List Reservation ↦
      items.all (fun item ↦ decide (item.finishNs ≤ finish))) reservations
    simpa only [List.all_map, Function.comp_def, saved.windows] using same

theorem exact_state (saved : Admission original inputs supply bound finish)
    (actions : target.actions = original.actions)
    (closed : ClosedOperationEnvironment.actionsClosed original.actions = true)
    (reservations : target.groups.map CertifiedGroup.reservation =
      original.groups.map CertifiedGroup.reservation) :
    (admission saved actions closed reservations).memory.final = saved.memory.final := rfl

#verify_clean load_eq
#verify_clean admission
#verify_clean exact_state
end FormalRV.QParamSpecSys.GuardedAdmissionReuse
