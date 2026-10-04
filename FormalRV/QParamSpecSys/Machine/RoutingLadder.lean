import FormalRV.QParamSpecSys.Machine.DecodeBatching
import FormalRV.QParamSpecSys.Execution.Protocol

/-! Local obligations for bounded routing groups. Each group obtains a new route and runs
its gates before an overlapping route can invalidate it. All latency and bandwidth facts use
the canonical SysProg model; there is no new route or memory semantics here. -/
namespace FormalRV.QParamSpecSys.RoutingLadder

open FormalRV.System.SysProg
set_option autoImplicit false

def capacity (bandwidth latency : Nat) : Nat := bandwidth * latency / 1000

theorem fits {count bandwidth latency : Nat} (positive : 0 < latency)
    (bounded : count ≤ capacity bandwidth latency) :
    MachineContract.ratePerUs count latency ≤ bandwidth := by
  apply DecodeBatching.rate_fits positive
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mp bounded

theorem maximal {count bandwidth latency : Nat} (positive : 0 < latency)
    (accepted : MachineContract.ratePerUs count latency ≤ bandwidth) :
    count ≤ capacity bandwidth latency := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    (DecodeBatching.rate_work positive accepted)

theorem impossible_pair {bandwidth latency : Nat} (positive : 0 < latency)
    (small : capacity bandwidth latency < 2) :
    ¬ MachineContract.ratePerUs 2 latency ≤ bandwidth := by
  intro accepted
  have := maximal positive accepted
  omega

/-- A local route capability suffices for a gate, independently of unrelated route history. -/
theorem gate_ready {env : String → Nat} {state : Protocol.State} {op : SysOp}
    {gate : Nat} {route : Protocol.Route} (kind : op.kind = .gate2q gate)
    (arity : (Lifetimes.keysOf env 1 op.qubits).length = 2)
    (unique : Lifetimes.unique (Lifetimes.keysOf env 1 op.qubits) = true)
    (present : route ∈ state.routes)
    (completed : route.readyAt ≤ Time.toNs env op.startAt)
    (covered : ∀ key ∈ Lifetimes.keysOf env 1 op.qubits, key ∈ route.keys) :
    Protocol.routeOK env state op = true := by
  simp only [Protocol.routeOK, kind, arity, beq_self_eq_true, unique, Bool.true_and]
  simp only [Protocol.routeReady, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
  exact ⟨route, present, completed, covered⟩

theorem ge2021_capacity :
    capacity 12 1500 = 18 ∧ MachineContract.ratePerUs 29 1500 = 20 ∧
    MachineContract.ratePerUs 18 1500 = 12 ∧
    MachineContract.ratePerUs 11 1500 = 8 := by decide +kernel

#verify_clean fits
#verify_clean maximal
#verify_clean impossible_pair
#verify_clean gate_ready
#verify_clean ge2021_capacity
end FormalRV.QParamSpecSys.RoutingLadder
