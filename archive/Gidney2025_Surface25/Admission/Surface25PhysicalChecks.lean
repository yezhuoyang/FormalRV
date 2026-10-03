import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Trace
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25ProtocolPrefix
import FormalRV.QParamSpecSys.PhysicalSSAAssembly

/-! Static physical admission of the exact 5209-operation source expansion. Every operation
must belong to the supported physical instruction set, every virtual identity is in its
declared register, and every allocation and record write has a unique SSA identity. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25PhysicalChecks
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def totals := program.totals.get (by decide +kernel)

theorem supported : Surface25Trace.ops.all (VerifiedResources.supported program.env) = true := by
  decide +kernel

theorem factories : Surface25Trace.ops.all
    (VerifiedResources.factoryFits timing program.env []) = true := by decide +kernel

theorem bounds : Surface25Trace.ops.all
    (VerifiedResources.withinDeclarations program.env totals) = true := by decide +kernel

theorem allocations_exact : WholeTraceSSA.allocations program.env Surface25Trace.ops =
    (List.range 624).map (fun i ↦ ((.anc, i) : Lifetimes.Key)) := by rfl

theorem writes_exact : ProtocolSSA.writes program.env Surface25Trace.ops =
    ProtocolSSA.writes program.env Surface25ProtocolPrefix.ops := by rfl

theorem ssa : WholeTraceSSA.check program.env Surface25Trace.ops = true := by
  apply PhysicalSSAAssembly.checked
  · rw [allocations_exact]
    exact List.nodup_range.map (fun _ _ equal ↦ (Prod.mk.inj equal).2)
  · rw [writes_exact]
    exact ProtocolSSA.all_writes_unique Surface25ProtocolPrefix.execution.run
      (by simp [Protocol.initial])

#verify_clean supported
#verify_clean factories
#verify_clean bounds
#verify_clean allocations_exact
#verify_clean writes_exact
#verify_clean ssa
end FormalRV.Audit.SystemPaperInputs.Surface25PhysicalChecks
