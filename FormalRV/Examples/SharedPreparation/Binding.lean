import FormalRV.Examples.SharedPreparation.Surface

/-! Bind fresh compiler text to the saved certificate without reconstructing the certificate.
The parsed program, machine quantities and complete specification fields must all agree. -/
namespace FormalRV.Examples.SharedPreparation.Binding
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_contract_text resource_source_text from
  "FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog"
sys_def_shared current from "FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog"
sys_contract_fields specFields "spec" from
  "FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog"

theorem program_bound : current = Surface.program := by rfl
theorem machine_bound : machineFields = Surface.machineFields := by rfl
theorem specifications_bound : specFields = Surface.specFields := by rfl

#verify_clean program_bound
#verify_clean machine_bound
#verify_clean specifications_bound
end FormalRV.Examples.SharedPreparation.Binding
