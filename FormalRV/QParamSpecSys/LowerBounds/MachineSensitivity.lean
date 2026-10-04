import FormalRV.QParamSpecSys.LowerBounds.ServiceWork
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Sensitivity rules for the existing resource checker. Supply comparisons include every
service axis. Latencies remain explicit inputs to the operation weights and occupied windows.
-/
namespace FormalRV.QParamSpecSys.MachineSensitivity
open FormalRV.System.SysProg MachineContract
set_option autoImplicit false

/-- Exact characterization of the service check. The peak argument must still be justified by
the physical lifetime proof; this equivalence does not create qubit ownership. -/
theorem check_iff_requirements (timing : SysParams) (env : String → Nat) (supply : Supply)
    (peak : Nat) (ops : List SysOp) (extra : Axis → SysOp → Nat) :
    MachineContract.check timing env supply peak ops extra = true ↔
      ops.all (timed timing env) = true ∧ peak ≤ supply.qubits ∧
        ∀ axis, capacity (requiredSupply timing env peak ops extra) axis ≤ capacity supply axis := by
  simp only [MachineContract.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    required_capacity]
  constructor
  · intro accepted
    exact ⟨accepted.1.1, accepted.1.2, fun axis ↦ accepted.2 axis axis.mem_all⟩
  · intro accepted
    exact ⟨⟨accepted.1, accepted.2.1⟩, fun axis _ ↦ accepted.2.2 axis⟩

/-- A witnessed instantaneous overload excludes every certificate of that fixed timed trace,
even when its independent operation order changes. This is stronger than a checker returning none.
-/
theorem overload_refutes {timing : SysParams} {env : String → Nat} {supply : Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {body : SysProg}
    (ops : List SysOp) (axis : Axis) (time : Nat)
    (overloaded : capacity supply axis < Laws.loadAt
      (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env ops) time)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : candidate.ops.Perm ops) : False := by
  have fits := VerifiedResources.services_fit candidate axis time
  rw [ScheduledResources.loadAt_permutation timing env _ same time] at fits
  omega

/-- Tightening a capacity below the trace's requirement cannot be concealed by a different
certificate producer. The theorem is uniform in gates, factories, decoders and all bandwidths. -/
theorem requirement_necessary {timing : SysParams} {env : String → Nat} {supply : Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {body : SysProg}
    (ops : List SysOp)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : candidate.ops.Perm ops) (axis : Axis) :
    Laws.peakSpec (weight timing env axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing env ops) ≤ capacity supply axis := by
  unfold Laws.peakSpec
  have foldBound (xs : List Nat) (bound init : Nat) (hi : init ≤ bound)
      (hx : ∀ x ∈ xs, x ≤ bound) : xs.foldl max init ≤ bound := by
    induction xs generalizing init with
    | nil => exact hi
    | cons x xs ih =>
      exact ih _ (max_le hi (hx x (by simp))) (fun y hy ↦ hx y (by simp [hy]))
  apply foldBound _ _ _ (Nat.zero_le _)
  intro value member
  obtain ⟨window, _, rfl⟩ := List.mem_map.mp member
  have fits := VerifiedResources.services_fit candidate axis window.1
  rw [ScheduledResources.loadAt_permutation timing env _ same window.1] at fits
  exact fits

#verify_clean check_iff_requirements
#verify_clean overload_refutes
#verify_clean requirement_necessary
end FormalRV.QParamSpecSys.MachineSensitivity
