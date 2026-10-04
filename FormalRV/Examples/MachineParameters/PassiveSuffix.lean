import FormalRV.Examples.MachineParameters.Sweep
import FormalRV.QParamSpecSys.Execution.LifetimePassiveSuffix

/-! Recover the two-measurement prefix of a parsed example without replaying its execution.
The prefix clock differs from the full trace's clock; lease readiness and the historical peak
must remain exact. Real allocation, release, gate and factory-workspace instructions are controls. -/
namespace FormalRV.Examples.MachineParameters.PassiveSuffix
open FormalRV.System.SysProg FormalRV.QParamSpecSys LifetimePassiveSuffix
open FormalRV.Examples.MachineParameters.Sweep.decoder_slots (ops timing program)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def inputs : List Lifetimes.Key := [(.data, 0), (.data, 1)]
def final := (Lifetimes.run timing program.env ops (Lifetimes.initial inputs)).get
  (by decide +kernel)
theorem full_run : Lifetimes.run timing program.env ops (Lifetimes.initial inputs) = some final := by
  decide +kernel

theorem decoders_empty : ∀ op ∈ ops.drop 2, emptyFootprint program.env op := by
  have checked : (ops.drop 2).all (fun op ↦ decide (emptyFootprint program.env op)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

def recovered := { final with lastStart := clockAfter program.env (ops.take 2) 0 }

theorem recovered_run : Lifetimes.run timing program.env (ops.take 2)
    (Lifetimes.initial inputs) = some recovered := by
  apply recover_prefix (rest := ops.drop 2) (Lifetimes.initial_live_le_peak _) decoders_empty
  rw [List.take_append_drop]
  exact full_run

theorem clock_restored : final.lastStart = 1000 ∧ recovered.lastStart = 0 := by decide +kernel
theorem readiness_preserved : recovered.live.map Lifetimes.Lease.busyUntil = [1000, 1000] := by
  decide +kernel
theorem historical_peak : recovered.peak = 2 := by decide +kernel

def earlyGate := { Sweep.gate1_latency.ops.get ⟨0, by decide +kernel⟩ with
  startAt := ⟨.lit 999, .ns⟩ }
theorem early_gate_rejected : Lifetimes.step timing program.env recovered earlyGate = none := by
  decide +kernel

theorem gate_not_passive : ¬ emptyFootprint program.env earlyGate := by decide +kernel
theorem allocation_not_passive : ¬ emptyFootprint program.env
    (Sweep.ancilla_latency.ops.get ⟨0, by decide +kernel⟩) := by decide +kernel
theorem release_not_passive : ¬ emptyFootprint program.env
    (Sweep.ancilla_latency.ops.get ⟨2, by decide +kernel⟩) := by decide +kernel
theorem factory_workspace_not_passive : ¬ emptyFootprint program.env
    (Sweep.factory_slots.ops.get ⟨1, by decide +kernel⟩) := by decide +kernel

def decoderWithOperand := { ops.get ⟨2, by decide +kernel⟩ with qubits := earlyGate.qubits }
theorem decoder_operand_not_erased : ¬ emptyFootprint program.env decoderWithOperand := by
  decide +kernel

#verify_clean full_run
#verify_clean decoders_empty
#verify_clean recovered_run
#verify_clean clock_restored
#verify_clean readiness_preserved
#verify_clean historical_peak
#verify_clean early_gate_rejected
#verify_clean gate_not_passive
#verify_clean allocation_not_passive
#verify_clean release_not_passive
#verify_clean factory_workspace_not_passive
#verify_clean decoder_operand_not_erased
end FormalRV.Examples.MachineParameters.PassiveSuffix
