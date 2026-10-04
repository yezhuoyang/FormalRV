import FormalRV.Examples.GE2021Preparation.TraceData
import FormalRV.QParamSpecSys.Materialize.PrimitiveSourceImport

/-! The complete parsed file represented by the parser's canonical instruction spine.
The importer compares every instruction field against the file before reusing cached data.
Machine and budget fields retain the fixed baseline; resource admission is a separate proof. -/
namespace FormalRV.Examples.GE2021Preparation.LinkedInput
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false

sys_def_primitive program from "FormalRV/Examples/GE2021Preparation/input.sysprog"
  using TraceData.ops

abbrev machineFields := Input.machineFields
abbrev specFields := Input.specFields
abbrev timing := Input.timing
abbrev supply := Input.supply
abbrev budget := Input.budget

theorem machine_bound :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true :=
  by decide +kernel

theorem program_budget : budget.qubits = 1457 ∧ budget.runtimeNs = 9813580 := Input.program_budget

#verify_clean machine_bound
#verify_clean program_budget
end FormalRV.Examples.GE2021Preparation.LinkedInput
