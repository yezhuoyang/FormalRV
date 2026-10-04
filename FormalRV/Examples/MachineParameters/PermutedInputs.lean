import FormalRV.Examples.MachineParameters.PassiveSuffix
import FormalRV.QParamSpecSys.CallLeases.LifetimePermutedInputs

/-! Exact input-order transport on a parsed measurement prefix, plus private preparation with
two retained caller leases. These are memory-region proofs, not permission to return before
the source's required decoding or to leave private ancillas allocated in a complete program. -/
namespace FormalRV.Examples.MachineParameters.PermutedInputs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open PassiveSuffix
open Sweep.decoder_slots (ops timing program)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def swappedInputs : List Lifetimes.Key := [(.data, 1), (.data, 0)]
theorem order : swappedInputs.Perm inputs := by decide +kernel
def moved := LifetimePermutedInputs.transport recovered_run order

theorem moved_run : Lifetimes.run timing program.env (ops.take 2)
    (Lifetimes.initial swappedInputs) = some moved.ledger := moved.executed

theorem moved_peak : moved.ledger.peak = 2 := by
  exact (LifetimePermutedInputs.exact_peak recovered_run order).trans historical_peak

theorem moved_leases : moved.ledger.live =
    [⟨(.data, 1), 1000⟩, ⟨(.data, 0), 1000⟩] := by decide +kernel

theorem ready_at_return : moved.ledger.live.all
    (fun lease ↦ decide (lease.busyUntil ≤ 1000)) = true :=
  LifetimePermutedInputs.readiness recovered_run order 1000 (by decide +kernel)

theorem preserves_both_inputs : CallLifetimeContract.preservesInputs program.env swappedInputs
    (ops.take 2) moved.ledger = true :=
  LifetimePermutedInputs.inputs_preserved recovered_run order (by decide +kernel)

theorem no_private_returns : CallLifetimeContract.retained swappedInputs moved.ledger = [] := by
  exact (LifetimePermutedInputs.private_returns recovered_run order).trans (by decide +kernel)

theorem duplicate_is_not_transport : ¬ ([(Reg.data, 0), (.data, 0)] : List Lifetimes.Key).Perm
    inputs := by decide +kernel
theorem missing_is_not_transport : ¬ ([(Reg.data, 0)] : List Lifetimes.Key).Perm inputs := by
  decide +kernel
theorem namespace_is_not_transport : ¬ ([(Reg.anc, 1), (.data, 0)] : List Lifetimes.Key).Perm
    inputs := by decide +kernel

def privateOps := Sweep.ancilla_latency.ops.take 1
def privateReference := (Lifetimes.run Sweep.ancilla_latency.timing
  Sweep.ancilla_latency.program.env privateOps (Lifetimes.initial inputs)).get (by decide +kernel)
theorem private_run : Lifetimes.run Sweep.ancilla_latency.timing Sweep.ancilla_latency.program.env
    privateOps (Lifetimes.initial inputs) = some privateReference := by decide +kernel
def privateMoved := LifetimePermutedInputs.transport private_run order

theorem private_peak : privateMoved.ledger.peak = 3 := by
  exact (LifetimePermutedInputs.exact_peak private_run order).trans (by decide +kernel)

theorem private_lease_kept : CallLifetimeContract.retained swappedInputs privateMoved.ledger =
    [⟨(.anc, 0), 1250⟩] := by
  exact (LifetimePermutedInputs.private_returns private_run order).trans (by decide +kernel)

#verify_clean order
#verify_clean moved_run
#verify_clean moved_peak
#verify_clean moved_leases
#verify_clean ready_at_return
#verify_clean preserves_both_inputs
#verify_clean no_private_returns
#verify_clean duplicate_is_not_transport
#verify_clean missing_is_not_transport
#verify_clean namespace_is_not_transport
#verify_clean private_run
#verify_clean private_peak
#verify_clean private_lease_kept
end FormalRV.Examples.MachineParameters.PermutedInputs
