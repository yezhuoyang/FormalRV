import FormalRV.Examples.ScalableResourceBounds.RepeatedRouteHistory
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Complete source-file admission with retained arithmetic operands. The physical execution
is imported from a distinct literal-operand source through the checked normalization bridge.
Source/call admission and the printed lower/upper bounds remain attached to this actual file. -/
namespace FormalRV.Examples.ScalableResourceBounds.ArithmeticRouteHistory
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/arithmetic_route_history.sysprog"

theorem normalized : raw.map (OperandNormalization.operation program.env) = RepeatedRouteHistory.raw := by
  decide +kernel

theorem different_syntax : raw ≠ RepeatedRouteHistory.raw := by decide +kernel

def reference : ExecutionComposition.Certificate timing program.env RepeatedRouteHistory.raw
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 2 where
  memoryAfter := RepeatedRouteHistory.execution.region.ledger
  protocolAfter := RepeatedRouteHistory.afterThird
  lifetime := by
    have equality := congrArg (fun ops ↦ Lifetimes.run timing program.env ops
      (Lifetimes.initial (VerifiedResources.dataInputs 2))) RepeatedRouteHistory.selected_raw
    exact equality.symm.trans RepeatedRouteHistory.execution.region.lifetime
  protocol := RepeatedRouteHistory.complete_reused_run
  peakBound := RepeatedRouteHistory.observations.1.le

def reused : ExecutionComposition.Certificate timing program.env raw
    (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 2 :=
  OperandNormalization.execution (by rw [normalized]; exact reference)

theorem returned : VerifiedResources.closed reused.memoryAfter = true := by
  change VerifiedResources.closed (IdentityTransport.memory OperandNormalization.identity
    RepeatedRouteHistory.execution.region.ledger) = true
  rw [OperandNormalization.memory]
  exact RepeatedRouteHistory.execution.region.returned

theorem complete : Protocol.complete reused.protocolAfter = true := by
  change Protocol.complete (IdentityTransport.protocol OperandNormalization.identity
    RepeatedRouteHistory.afterThird) = true
  rw [OperandNormalization.protocol]
  exact RepeatedRouteHistory.all_records_preserved.2.2

def regionReused : VerifiedResources.Certificate timing program.env supply factories 2
    (Materialize.asProgram raw) := ExecutionComposition.verified reused
      (by decide +kernel) (by decide +kernel) returned complete (by decide +kernel)

theorem selected_raw : IndexedSchedule.select execution.raw execution.schedule.order = raw := by
  decide +kernel

def executionReused : ScheduledResources.FileCertificate timing supply factories program :=
  {execution with region := by rw [selected_raw]; exact regionReused}

def vmReused : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨{certificate with execution := executionReused}, vm_certificate.source⟩

theorem ssa : WholeTraceSSA.check program.env raw = true :=
  OperandNormalization.ssa (by rw [normalized]; exact RepeatedRouteHistory.executed_trace_ssa_checked)

theorem observations : regionReused.ledger.peak = 2 ∧
    TextResourceAudit.completionNs timing program.env raw = 7800 := by
  constructor
  · exact RepeatedRouteHistory.observations.1
  · decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧ 3300 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

#verify_clean normalized
#verify_clean different_syntax
#verify_clean reference
#verify_clean reused
#verify_clean returned
#verify_clean complete
#verify_clean regionReused
#verify_clean executionReused
#verify_clean vmReused
#verify_clean ssa
#verify_clean observations
#verify_clean every_schedule
end FormalRV.Examples.ScalableResourceBounds.ArithmeticRouteHistory
