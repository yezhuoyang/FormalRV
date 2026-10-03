import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Trace
import FormalRV.QParamSpecSys.ProtocolAssembly
import FormalRV.QParamSpecSys.ProtocolSSA

/-! Saved routing and record execution of the entire physical extraction body. The required
trailing decoder is deliberately a separate compositional protocol step, not an omitted one. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ProtocolPrefix
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000
set_option sys.checkedFold.segmentItems 16
set_option sys.borrowedAssembly.progressFile
  "compiler/_scratch/resource-review/surface25-protocol-prefix-stage.txt"

def ops := Surface25Trace.ops.take 5208
def execution : ProtocolAssembly.Execution timing program.env ops (Protocol.initial []) := by
  protocol_run_by_parts
theorem record_keys : execution.final.records.map Protocol.Record.key =
    ProtocolSSA.writes program.env ops := by
  simpa only [Protocol.initial, List.map_nil, List.nil_append] using
    (ProtocolSSA.run_keys execution.run)
theorem ready : ∀ record ∈ execution.final.records, record.readyAt ≤ 202175 := by
  have checked : execution.final.records.all (fun record ↦ decide (record.readyAt ≤ 202175)) =
      true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked
theorem clock : execution.final.lastStart ≤ 202175 := by decide +kernel
theorem record_count : execution.final.records.length = 624 := by decide +kernel
theorem record_bounds : execution.final.records.all
    (fun record ↦ record.key.1 == .syndrome && record.key.2 < 624) = true := by decide +kernel
#verify_clean execution
#verify_clean record_keys
#verify_clean ready
#verify_clean clock
#verify_clean record_count
#verify_clean record_bounds
end FormalRV.Audit.SystemPaperInputs.Surface25ProtocolPrefix
