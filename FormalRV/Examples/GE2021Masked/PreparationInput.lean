import FormalRV.QParamSpecSys.Commands.GadgetContextReuse
import FormalRV.Examples.GE2021PreparationShared.RelocationInput

/-! Bind the compiler-emitted returning preparation to the saved implementation.
The scoped reader compares every gadget field, including both nested extraction
definitions. It does not import or claim a certificate for the excluded caller. -/
namespace FormalRV.Examples.GE2021Masked.PreparationInput
open FormalRV.System.SysProg QParamSpecSys GE2021PreparationShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_reuse_gadget_context helpers interfaces expressions machineFields
  from "FormalRV/Examples/GE2021Masked/contracted.sysprog"
  using RelocationInput.program.gadgets

theorem exact_helpers : helpers = RelocationInput.program.gadgets := rfl

theorem exact_interfaces : interfaces = RelocationInput.interfaces := rfl

theorem exact_machine : machineFields = RelocationInput.machineFields := rfl

theorem helper_names : helpers.map (·.name) =
    ["surfaceRound", "surfaceRoundLogicalAncilla", "prepareYReturn"] := rfl

#verify_clean exact_helpers
#verify_clean exact_interfaces
#verify_clean exact_machine
#verify_clean helper_names
end FormalRV.Examples.GE2021Masked.PreparationInput
