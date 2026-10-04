import FormalRV.QParamSpecSys.Commands.GadgetContextReuse
import FormalRV.Examples.GE2021PreparationShared.Input

/-! Read the real masked caller and reuse its two exact extraction definitions. Only the
library and public declarations are imported here; this is not a proof of the whole caller.
The large caller body is excluded by the scoped reader; the full compiler/VM audit binds
that program separately. No expanded execution is copied into a kernel definition.
-/
namespace FormalRV.Examples.GE2021Masked.HelperInput
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_reuse_gadget_context helpers interfaces expressions machineFields
  from "FormalRV/Examples/GE2021Masked/cPrepMasked.sysprog"
  using GE2021PreparationShared.Input.program.gadgets

theorem exact_helpers : helpers = GE2021PreparationShared.Input.program.gadgets := rfl

theorem exact_interfaces : interfaces = GE2021PreparationShared.Input.interfaces := rfl

theorem exact_machine : machineFields = GE2021PreparationShared.Input.machineFields := rfl

theorem helper_names : helpers.map (·.name) =
    ["surfaceRound", "surfaceRoundLogicalAncilla"] := rfl

#verify_clean exact_helpers
#verify_clean exact_interfaces
#verify_clean exact_machine
#verify_clean helper_names
end FormalRV.Examples.GE2021Masked.HelperInput
