import FormalRV.Examples.DeliveryPorts.Resources
import FormalRV.QParamSpecSys.FactoryAdmission

/-! Frozen pre-fix native outputs, imported through the ordinary system parser and contract
reader. These are rejection witnesses, not resource certificates. Parsing remains trusted;
every footprint and rejection equation below is checked by the kernel. -/

namespace FormalRV.Examples.DeliveryPorts.FactoryAudit

open FormalRV.System.SysProg FormalRV.QParamSpecSys

namespace WrongT
sys_def_shared program from "FormalRV/Examples/DeliveryPorts/FactoryBefore/t_wrong_output.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/DeliveryPorts/FactoryBefore/t_wrong_output.sysprog"
def ops := (Lifetimes.flatten program.body).get (by decide +kernel)
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
end WrongT

namespace WrongCCZ
sys_def_shared program from "FormalRV/Examples/DeliveryPorts/FactoryBefore/ccz_wrong_output.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/DeliveryPorts/FactoryBefore/ccz_wrong_output.sysprog"
def ops := (Lifetimes.flatten program.body).get (by decide +kernel)
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
end WrongCCZ

namespace ZeroWorkspace
sys_def_shared program from "FormalRV/Examples/DeliveryPorts/FactoryBefore/t_zero_workspace.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/DeliveryPorts/FactoryBefore/t_zero_workspace.sysprog"
def ops := (Lifetimes.flatten program.body).get (by decide +kernel)
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
end ZeroWorkspace

/-- Actual emitted requests disagree with their actual printed factory contracts. -/
theorem frozen_output_mismatches :
    (actualPorts WrongT.ops).map List.length = [7] ∧
    WrongT.factories.map VerifiedResources.FactoryFootprint.outputQubits = [1, 1] ∧
    (actualPorts WrongCCZ.ops).map List.length = [21] ∧
    WrongCCZ.factories.map VerifiedResources.FactoryFootprint.outputQubits = [7, 7] := by
  decide +kernel

theorem frozen_zero_workspace :
    (deliveries ZeroWorkspace.ops).map (fun op ↦
      (Lifetimes.workspaceKeys ZeroWorkspace.program.env op).length) = [0] ∧
    ZeroWorkspace.factories.map VerifiedResources.FactoryFootprint.workspaceQubits = [0, 0] := by
  decide +kernel

theorem frozen_files_refused :
    WrongT.ops.all (VerifiedResources.factoryFits WrongT.timing WrongT.program.env
      WrongT.factories) = false ∧
    WrongCCZ.ops.all (VerifiedResources.factoryFits WrongCCZ.timing WrongCCZ.program.env
      WrongCCZ.factories) = false ∧
    ZeroWorkspace.ops.all (VerifiedResources.factoryFits ZeroWorkspace.timing
      ZeroWorkspace.program.env ZeroWorkspace.factories) = false := by
  decide +kernel

/-- Authored contracts for the real positive examples still cover every emitted request. -/
theorem valid_deliveries_accepted :
    TSerial.ops.all (VerifiedResources.factoryFits TSerial.timing (fun _ ↦ 0)
      TSerial.factories) = true ∧
    CCZSerial.ops.all (VerifiedResources.factoryFits CCZSerial.timing (fun _ ↦ 0)
      CCZSerial.factories) = true := by
  decide +kernel

#verify_clean frozen_output_mismatches
#verify_clean frozen_zero_workspace
#verify_clean frozen_files_refused
#verify_clean valid_deliveries_accepted

end FormalRV.Examples.DeliveryPorts.FactoryAudit
