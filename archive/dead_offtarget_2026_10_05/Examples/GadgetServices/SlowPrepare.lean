import FormalRV.Examples.GadgetServices.QuantifiedNestedZero
import FormalRV.Examples.GadgetServices.MachineBatchFamily

/-! Parsed nested calls on a distinct synthetic machine, with matching universal retiming floor. -/
namespace FormalRV.Examples.GadgetServices.SlowPrepare
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/GadgetServices/quantified_nested_slow_prepare.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 8750 := by
  decide +kernel

def machineContext : MachineBatchFamily.Context where
  timing := timing
  supply := supply
  resetPositive := by decide +kernel
  gatePositive := by decide +kernel
  qubits := by decide +kernel
  admitted := by intro axis; cases axis <;> decide +kernel

theorem every_schedule_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    8750 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor raw candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work timing program.env [] .ancilla raw = 8750 := by
    decide +kernel
  rw [work] at floor
  change 8750 ≤ 1 * _ at floor
  omega

/-- Any batch length, not only the parsed five-trip witness. -/
theorem family_lower (env : String → Nat) (abase epoch n : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions
      (MachineBatchFamily.trace machineContext abase epoch n) candidate.ops) :
    n * 1750 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  have bound := MachineBatchFamily.every_schedule_floor machineContext env abase epoch n
    candidate same .ancilla
  have reset_time : machineContext.timing.resetNs = 1750 := by decide +kernel
  have gate_time : machineContext.timing.gate1qNs = 100 := by decide +kernel
  have work : ProgramResourceBounds.work machineContext.timing env [] .ancilla
      (MachineBatchFamily.body machineContext abase epoch 0) = 1750 := by
    simp [ProgramResourceBounds.work, MachineBatchFamily.body, BatchMemoryFamily.operation,
      SingleGateCall.operation, MachineContract.weight, MachineContract.preparedQubits,
      MachineContract.ratePerUs, VerifiedResources.factoryDemand, opHoldNsAt, opHoldNs,
      wGate, nexpr_eval, reset_time, gate_time]
  rw [work] at bound
  change n * 1750 ≤ 1 * TextResourceAudit.completionNs timing env candidate.ops at bound
  omega

theorem family_upper (env : String → Nat) (abase epoch n : Nat) :
    TextResourceAudit.completionNs timing env
      (MachineBatchFamily.trace machineContext abase epoch n) ≤ epoch + n * 1750 :=
  MachineBatchFamily.upper_time machineContext env abase epoch n

#verify_clean family_lower
#verify_clean family_upper
#verify_clean hand_observation
#verify_clean machineContext
#verify_clean every_schedule_lower
end FormalRV.Examples.GadgetServices.SlowPrepare
