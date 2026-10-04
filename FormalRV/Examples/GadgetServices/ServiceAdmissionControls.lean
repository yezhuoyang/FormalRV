import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.GadgetServices.ServiceAdmissionControls
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def original from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
def timing := (HeaderTiming.read original.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machine).toOption.get (by decide +kernel)
def extra := VerifiedResources.factoryDemand ([0, 1].filterMap
  (AuthoredResourceSpec.readFactory fields))
def admitted (fs : List (String × Nat)) (m : MachineContract.Supply) (file : SysFile) :=
  (SourceServices.certify 64 timing extra fs m file).isSome

def raw := (Materialize.materialize 64 original.witness original.gadgets original.body).get
  (by decide +kernel)
def oneSlot : MachineContract.Supply := {supply with gates := 1}

theorem primitive_check_misses_reservation_overlap :
    MachineContract.check timing original.env oneSlot 2 raw extra = true := by decide +kernel

theorem whole_call_overlap_refused : admitted fields oneSlot original = false := by decide +kernel

theorem sufficient_capacity_accepted : admitted fields supply original = true := by decide +kernel

def withoutProfiles := fields.filter (fun entry ↦ !entry.1.startsWith "pulse_reserved_")
theorem absent_profile_refused : admitted withoutProfiles supply original = false := by
  decide +kernel

def replaceField (fs : List (String × Nat)) (key : String) (value : Nat) :=
  fs.map (fun entry ↦ if entry.1 == key then (key, value) else entry)

theorem understated_profile_refused :
    admitted (replaceField fields "pulse_reserved_gates" 0) supply original = false := by
  decide +kernel

sys_def nestedFile from "FormalRV/Examples/GadgetServices/nested.sysprog"
sys_contract_fields nestedFields "spec" from "FormalRV/Examples/GadgetServices/nested.sysprog"
theorem nested_reservations_not_primitive_peaks :
    admitted (replaceField nestedFields "outer_reserved_gates" 1) supply nestedFile = false := by
  decide +kernel

def repeatFile (count : Nat) : SysFile := {original with
  body := .forRange "i" (.lit 3) (.lit (3 + count)) ⟨.lit 1000, .ns⟩
    (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩)}
theorem repeated_instances_accepted :
    [0, 1, 2, 17, 129].all (fun n ↦ admitted fields oneSlot (repeatFile n)) = true := by
  decide +kernel

def touching : SysFile := {original with
  body := .seq (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩)
    (.call "pulse" [.lit 1] ⟨.lit 1000, .ns⟩)}
theorem touching_reservations_accepted : admitted fields oneSlot touching = true := by
  decide +kernel

def emptyBody : SysFile := {original with
  gadgets := original.gadgets.map (fun gadget ↦ {gadget with body := .skip})}
theorem empty_callee_still_reserves : admitted fields oneSlot emptyBody = false := by
  decide +kernel

sys_def factoryFile from "FormalRV/Examples/GadgetServices/factory.sysprog"
sys_contract_fields factoryFields "spec" from "FormalRV/Examples/GadgetServices/factory.sysprog"
def axes := ["gates", "factories", "decoders", "classical_data_bandwidth",
  "qubit_routing_bandwidth", "ancilla_bandwidth"]
theorem every_factory_axis_checked : axes.all (fun axis ↦
    admitted (replaceField factoryFields ("makeState_reserved_" ++ axis) 0)
      supply factoryFile == false) = true := by decide +kernel

#verify_clean primitive_check_misses_reservation_overlap
#verify_clean whole_call_overlap_refused
#verify_clean sufficient_capacity_accepted
#verify_clean absent_profile_refused
#verify_clean understated_profile_refused
#verify_clean nested_reservations_not_primitive_peaks
#verify_clean repeated_instances_accepted
#verify_clean touching_reservations_accepted
#verify_clean empty_callee_still_reserves
#verify_clean every_factory_axis_checked
end FormalRV.Examples.GadgetServices.ServiceAdmissionControls
