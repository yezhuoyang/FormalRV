import FormalRV.QParamSpecSys.Materialize.PrimitiveSourceImport
import FormalRV.QParamSpecSys.Certificate.OperationListChecks
import FormalRV.Examples.GE2021Preparation.Budget

/-! The list representation is the exact existing parser tree, and reuses the same complete
small resource certificate. Missing, extra and reordered instructions are rejected on import. -/
namespace FormalRV.Examples.GE2021Preparation.PrimitiveImportControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false

sys_def_primitive program from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
  using Budget.ops

theorem exact_source : program = Budget.program := by rfl

theorem normalized : Budget.ops.all (PrimitiveSourceList.normalized program.witness) = true :=
  by decide +kernel

-- More than two reflected chunks exercise the generic conjunction rule.
sys_trace localOps := some ((List.replicate 16 Budget.ops).flatten)

theorem normalized_chunks : localOps.all (PrimitiveSourceList.normalized program.witness) = true :=
  by sys_check_operations

theorem materialized :
    Materialize.materialize (Budget.ops.length + 1) program.witness program.gadgets program.body =
      some Budget.ops :=
  PrimitiveSourceList.materialize_spine program.witness Budget.ops (by decide +kernel) normalized

theorem source :
    Materialize.Expands program.gadgets program.witness [] [] 0 program.body Budget.ops :=
  (Materialize.materialize_sound materialized).2

def certificate : TextResourceAudit.ScheduledCertificate Budget.machineFields Budget.specFields
    program := exact_source.symm ▸ Budget.certificate

/-- error: cached primitive list has missing instructions -/
#guard_msgs in
sys_def_primitive missing from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
  using Budget.ops.take 8

/-- error: cached primitive list has extra instructions -/
#guard_msgs in
sys_def_primitive extra from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
  using Budget.ops ++ Budget.ops

/-- error: cached primitive instruction 0 differs from the source -/
#guard_msgs in
sys_def_primitive reordered from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
  using Budget.ops.reverse

#verify_clean exact_source
#verify_clean normalized
#verify_clean normalized_chunks
#verify_clean materialized
#verify_clean source
#verify_clean certificate
end FormalRV.Examples.GE2021Preparation.PrimitiveImportControls
