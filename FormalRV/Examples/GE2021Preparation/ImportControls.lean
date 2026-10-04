import FormalRV.QParamSpecSys.Commands.SharedSource
import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! Structural controls for the large-file importer. These establish source and trace
fidelity, including factory workspace and nested guards; they do not admit resources. -/
namespace FormalRV.Examples.GE2021Preparation.ImportControls
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Factory
sys_def original from "FormalRV/Examples/GadgetServices/factory.sysprog"
sys_def_shared shared from "FormalRV/Examples/GadgetServices/factory.sysprog"
theorem exact_source : shared = original := rfl
#verify_clean exact_source
end Factory

namespace Guarded
sys_def original from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"
sys_def_shared shared from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"
theorem exact_source : shared = original := rfl
#verify_clean exact_source
end Guarded

namespace Budget
sys_def original from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
sys_def_shared shared from "FormalRV/Examples/GE2021Preparation/budget.sysprog"
theorem exact_source : shared = original := rfl
sys_trace ops := Materialize.materialize 100 shared.witness shared.gadgets shared.body
theorem exact_trace :
    Materialize.materialize 100 original.witness original.gadgets original.body = some ops :=
  by decide +kernel
#verify_clean exact_source
#verify_clean exact_trace
end Budget
end FormalRV.Examples.GE2021Preparation.ImportControls
