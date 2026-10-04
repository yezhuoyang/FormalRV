import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.MixedSystemCalls.Controls
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def accepted (file : SysFile) (machine fields : List (String × Nat)) :=
  (do
    let timing ← HeaderTiming.read file.header
    let supply ← (MachineContract.supplyOf machine).toOption
    let budget ← AuthoredResourceSpec.readBudget fields
    if !AuthoredResourceSpec.machineBinds machine file timing supply then none else do
    if !SourceCompletion.check timing file.gadgets file.witness fields 4096
        [] [] 0 file.body budget.runtimeNs then none else do
    let totals ← file.totals
    let raw ← Materialize.materialize 4096 file.witness file.gadgets file.body
    let ops := CallLifetimeContract.ordered file.env raw
    let factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
    let _ ← SourceOwnership.certify 4096 timing file
    let _ ← SourceServices.certify 4096 timing (VerifiedResources.factoryDemand factories)
      fields supply file
    let resource ← VerifiedResources.certify timing file.env supply factories
      (totals.data.eval file.env) (Materialize.asProgram ops)
    if budget.check resource then some () else none).isSome

namespace early_join
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/early_join.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_join.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_join.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end early_join

namespace early_frame
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/early_frame.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_frame.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_frame.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end early_frame

namespace early_workspace_release
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/early_workspace_release.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_workspace_release.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/early_workspace_release.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end early_workspace_release

namespace missing_workspace_release
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/missing_workspace_release.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/missing_workspace_release.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/missing_workspace_release.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end missing_workspace_release

namespace shared_data
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/shared_data.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/shared_data.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/shared_data.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end shared_data

namespace classical_capacity
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/classical_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/classical_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/classical_capacity.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end classical_capacity

namespace routing_capacity
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/routing_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/routing_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/routing_capacity.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end routing_capacity

namespace ancilla_capacity
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/ancilla_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/ancilla_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/ancilla_capacity.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end ancilla_capacity

namespace qubit_capacity
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/qubit_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/qubit_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/qubit_capacity.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end qubit_capacity

namespace hidden_data_gap
sys_def program from "FormalRV/Examples/MixedSystemCalls/controls/hidden_data_gap.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MixedSystemCalls/controls/hidden_data_gap.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MixedSystemCalls/controls/hidden_data_gap.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end hidden_data_gap

sys_def validProgram from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
sys_contract_fields validMachine "machine"
  from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
sys_contract_fields validFields "spec"
  from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"
theorem valid_accepted : accepted validProgram validMachine validFields = true := by decide +kernel
#verify_clean valid_accepted
end FormalRV.Examples.MixedSystemCalls.Controls
