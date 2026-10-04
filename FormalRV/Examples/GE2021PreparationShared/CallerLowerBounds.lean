import FormalRV.Examples.GE2021PreparationShared.CallerTrace
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor

/-! Bounds on every independently admitted retiming/reordering of the actual caller.
Routing work is additive across saved gadgets; an explicit release forces 729 live
qubits at once. Neither argument assumes the emitted start times or emitted peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerLowerBounds
open FormalRV.System.SysProg QParamSpecSys ProgramResourceBounds
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

theorem routing_work (actualEnv : String → Nat) :
    work Input.timing actualEnv [] .routing CallerTrace.operations = 233844000 :=
  (ServiceWorkTransport.image (ClosedOperationEnvironment.images env actualEnv
    CallerTrace.operations CallerTrace.closed) .routing).trans CallerTrace.routing_work

theorem routing_capacity_floor {actualEnv : String → Nat} {supply : MachineContract.Supply}
    {candidate : List SysOp} {qubits : Nat}
    (same : SameInstructions CallerTrace.operations candidate)
    (admitted : MachineContract.check Input.timing actualEnv supply qubits candidate
      (VerifiedResources.factoryDemand []) = true) :
    233844000 ≤ supply.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing actualEnv candidate := by
  have floor := ServiceWorkInterval.every_schedule same admitted .routing 0
    (fun _ _ ↦ Nat.zero_le _)
  simpa only [routing_work, Nat.sub_zero] using floor

theorem release_width (actualEnv : String → Nat) (base epoch : Nat) :
    (Lifetimes.releasedKeys actualEnv (CallerSource.release base epoch)).length = 729 := by
  have width : base+728+1-base = 729 := by omega
  simp [Lifetimes.releasedKeys, CallerSource.release, Lifetimes.keysOf,
    Lifetimes.siteKeys, siteKeysAt, nexpr_eval, width]

theorem release_member : CallerSource.release 30000 22792727 ∈ CallerTrace.operations := by
  simp only [CallerTrace.operations, List.mem_append, List.mem_singleton, or_true]

theorem qubit_floor {actualEnv : String → Nat} {supply : MachineContract.Supply}
    {width : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing actualEnv supply [] width program)
    (same : SameInstructions CallerTrace.operations candidate.ops) :
    729 ≤ candidate.ledger.peak := by
  have floor := ReleaseQubitFloor.every_schedule_floor candidate same _ release_member
  simpa only [release_width] using floor

theorem every_schedule {width : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing RelocationInput.program.env
      Input.supply [] width program)
    (same : SameInstructions CallerTrace.operations candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
        candidate.ops := by
  have work := routing_capacity_floor same candidate.capacity
  change 233844000 ≤ 12 * _ at work
  exact ⟨qubit_floor candidate same, by omega⟩

theorem authored :
    AuthoredResourceSpec.required RelocationInput.fields "peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required RelocationInput.fields "runtime_ns_min" =
      some 19487000 := RelocationInput.declared_lower

#verify_clean routing_work
#verify_clean routing_capacity_floor
#verify_clean release_width
#verify_clean release_member
#verify_clean qubit_floor
#verify_clean every_schedule
#verify_clean authored
end FormalRV.Examples.GE2021PreparationShared.CallerLowerBounds
