import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.IdleMaintenance.Controls
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def accepted (file : SysFile) (machine fields : List (String × Nat)) :=
  (do
    let timing ← HeaderTiming.read file.header
    let supply ← (MachineContract.supplyOf machine).toOption
    let totals ← file.totals
    let raw ← Materialize.materialize 4096 file.witness file.gadgets file.body
    let ops := CallLifetimeContract.ordered file.env raw
    let factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
    let _ ← SourceOwnership.certify 4096 timing file
    let _ ← SourceServices.certify 4096 timing (VerifiedResources.factoryDemand factories)
      fields supply file
    let _ ← VerifiedResources.certify timing file.env supply factories
      (totals.data.eval file.env) (Materialize.asProgram ops)
    pure ()).isSome

namespace missing_decode
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/missing_decode.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/missing_decode.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/missing_decode.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end missing_decode

namespace missing_release
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/missing_release.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/missing_release.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/missing_release.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end missing_release

namespace route_early
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/route_early.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/route_early.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/route_early.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end route_early

namespace shared_data
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/shared_data.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/shared_data.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/shared_data.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end shared_data

namespace shared_records
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/shared_records.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/shared_records.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/shared_records.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end shared_records

namespace decoder_capacity
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/decoder_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/decoder_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/decoder_capacity.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end decoder_capacity

namespace hidden_decoder_gap
sys_def program from "FormalRV/Examples/IdleMaintenance/controls/hidden_decoder_gap.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/controls/hidden_decoder_gap.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/controls/hidden_decoder_gap.sysprog"
theorem refused : accepted program machine fields = false := by decide +kernel
#verify_clean refused
end hidden_decoder_gap

sys_def validProgram from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
sys_contract_fields validMachine "machine"
  from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
sys_contract_fields validFields "spec"
  from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
theorem valid_accepted : accepted validProgram validMachine validFields = true := by decide +kernel
#verify_clean valid_accepted
end FormalRV.Examples.IdleMaintenance.Controls
