import FormalRV.QParamSpecSys.Commands.SharedSource

/-! Sharing is definitional equality with the existing reader, including long
primitive helpers and parametric nested calls/loops. No source transformation. -/
namespace FormalRV.Examples.ScalableResourceBounds.SharedSource
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_def original from
  "FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Surface7/two.sysprog"
sys_def_shared shared from
  "FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Surface7/two.sysprog"
theorem exactly_the_source : shared = original := by rfl

sys_def nested_original from "FormalRV/Examples/GadgetServices/quantified_nested.sysprog"
sys_def_shared nested_shared from "FormalRV/Examples/GadgetServices/quantified_nested.sysprog"
theorem exactly_the_nested_source : nested_shared = nested_original := by rfl

#verify_clean exactly_the_source
#verify_clean exactly_the_nested_source
end FormalRV.Examples.ScalableResourceBounds.SharedSource
