import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.CallStorage.Controls
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def original from "FormalRV/Examples/CallStorage/returned_magic.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/CallStorage/returned_magic.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/CallStorage/returned_magic.sysprog"
def timing := (HeaderTiming.read original.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machine).toOption.get (by decide +kernel)
def extra := VerifiedResources.factoryDemand ([0, 1].filterMap
  (AuthoredResourceSpec.readFactory fields))
def accepted (fs : List (String × Nat)) (file : SysFile) :=
  (SourceServices.certify 64 timing extra fs supply file).isSome

def replaceField (fs : List (String × Nat)) (key : String) (value : Nat) :=
  fs.map (fun entry ↦ if entry.1 == key then (key, value) else entry)

theorem factory_local_budget_refused :
    accepted (replaceField fields "produceMagic_peak_qubits_max" 1) original = false := by
  decide +kernel

theorem undeclared_return_refused :
    accepted (fields.filter (fun entry ↦ entry.1 != "produceMagic_returned_ancilla_qubits"))
      original = false := by decide +kernel

theorem incorrect_return_count_refused :
    accepted (replaceField fields "produceMagic_returned_ancilla_qubits" 2) original = false := by
  decide +kernel

theorem correct_return_accepted : accepted fields original = true := by decide +kernel

sys_def borrowedRelease from "FormalRV/Examples/CallStorage/controls/borrowed_release.sysprog"
sys_contract_fields releaseFields "spec"
  from "FormalRV/Examples/CallStorage/controls/borrowed_release.sysprog"
sys_def borrowedReallocation
  from "FormalRV/Examples/CallStorage/controls/borrowed_reallocation.sysprog"
sys_contract_fields reallocationFields "spec"
  from "FormalRV/Examples/CallStorage/controls/borrowed_reallocation.sysprog"

def raw (file : SysFile) := Materialize.materialize 64 file.witness file.gadgets file.body

def primitiveRun (file : SysFile) := (do
  let ops ← raw file
  Lifetimes.run timing file.env (CallLifetimeContract.ordered file.env ops)
    (Lifetimes.initial [])).isSome

theorem primitive_release_passes : primitiveRun borrowedRelease = true := by decide +kernel

theorem primitive_reallocation_passes : primitiveRun borrowedReallocation = true := by
  decide +kernel

theorem borrowed_release_refused : accepted releaseFields borrowedRelease = false := by
  decide +kernel

theorem borrowed_reallocation_refused :
    accepted reallocationFields borrowedReallocation = false := by
  decide +kernel

#verify_clean factory_local_budget_refused
#verify_clean undeclared_return_refused
#verify_clean incorrect_return_count_refused
#verify_clean correct_return_accepted
#verify_clean primitive_release_passes
#verify_clean primitive_reallocation_passes
#verify_clean borrowed_release_refused
#verify_clean borrowed_reallocation_refused
end FormalRV.Examples.CallStorage.Controls
