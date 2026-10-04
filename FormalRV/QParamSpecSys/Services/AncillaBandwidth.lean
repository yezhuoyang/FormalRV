import FormalRV.QParamSpecSys.Machine.MachineRates
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-!
Ancilla preparation uses the same interval reservations as classical traffic and routing.
Reservations are integral units per microsecond over half-open nanosecond windows. A batch
becomes available when its request finishes; no additional instantaneous completion traffic
is charged. Internal repeated preparation requires an implementation reservation of its own.
-/

namespace FormalRV.QParamSpecSys.MachineContract

open FormalRV.System.SysProg

/-- Capacity holds throughout any interval, including intervals crossing request boundaries.
The sum has units of service-units times nanoseconds per microsecond. -/
theorem check_interval_bound (timing : SysParams) (env : String → Nat) (supply : Supply)
    (qubitPeak : Nat) (ops : List SysOp) {extra : Axis → SysOp → Nat}
    (accepted : check timing env supply qubitPeak ops extra = true)
    (axis : Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (weight timing env axis (extra := extra)) (traceWindows timing env ops) t) ≤
        capacity supply axis * (finish - start) := by
  calc
    _ ≤ ∑ _t ∈ Finset.Ico start finish, capacity supply axis := by
      apply Finset.sum_le_sum
      intro t _
      exact check_service_bound timing env supply qubitPeak ops accepted axis t
    _ = _ := by simp [Nat.mul_comm]

/-- Every declared acquisition pays enough preparation service to cover its physical count. -/
theorem prepared_work_covered (timing : SysParams) (env : String → Nat) (op : SysOp)
    (extra : Axis → SysOp → Nat) (htimed : timed timing env op = true) :
    preparedQubits env op * 1000 ≤
      weight timing env .ancilla op extra * opHoldNsAt timing env op.kind := by
  by_cases positive : 0 < opHoldNsAt timing env op.kind
  · have cover := ratePerUs_covers_work (preparedQubits env op) _ positive
    have reserve : ratePerUs (preparedQubits env op) (opHoldNsAt timing env op.kind) ≤
        weight timing env .ancilla op extra := by
      simp only [weight]
      exact Nat.le_add_right _ _
    exact cover.trans (by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (opHoldNsAt timing env op.kind) reserve)
  · have zero : preparedQubits env op = 0 := by
      cases kind : op.kind <;> simp_all [timed, preparedQubits]
    simp [zero]

/-- Total acquisitions, including repeated use of a released physical identity, cost service. -/
theorem prepared_trace_work_covered (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (htimed : ops.all (timed timing env) = true) :
    (ops.map (preparedQubits env)).sum * 1000 ≤
      ProgramResourceBounds.work timing env factories .ancilla ops := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work]
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htimed
    simpa [ProgramResourceBounds.work, Nat.add_mul] using Nat.add_le_add
      (prepared_work_covered timing env op (VerifiedResources.factoryDemand factories) htimed.1)
      (ih htimed.2)

/-- Any admitted schedule preparing N qubits by T must satisfy 1000*N ≤ bandwidth*T. -/
theorem preparation_volume_bound {timing : SysParams} {env : String → Nat}
    {supply : Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (finish : Nat) (ends : ∀ window ∈ traceWindows timing env certificate.ops,
      window.2.1 ≤ finish) :
    (certificate.ops.map (preparedQubits env)).sum * 1000 ≤
      supply.ancillaQubitsPerUs * finish := by
  have timedTrace : certificate.ops.all (timed timing env) = true := by
    have accepted := certificate.capacity
    simp only [check, Bool.and_eq_true] at accepted
    exact accepted.1.1
  exact (prepared_trace_work_covered timing env factories certificate.ops timedTrace).trans
    (ProgramResourceBounds.work_le_capacity_time certificate .ancilla finish ends)

#verify_clean check_interval_bound
#verify_clean prepared_work_covered
#verify_clean prepared_trace_work_covered
#verify_clean preparation_volume_bound

end FormalRV.QParamSpecSys.MachineContract
