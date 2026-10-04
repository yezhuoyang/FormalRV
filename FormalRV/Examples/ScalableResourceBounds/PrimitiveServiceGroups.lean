import FormalRV.Examples.ScalableResourceBounds.PermutedPorts
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups

/-! Service packaging controls on the parsed mixed primitive body. Complete source/protocol/SSA
admission remains in PermutedPorts; the altered demand/window cases below test services only. -/
namespace FormalRV.Examples.ScalableResourceBounds.PrimitiveServiceGroups
open FormalRV.System.SysProg FormalRV.QParamSpecSys PermutedPorts
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def parent : GadgetServices.Reservation := ⟨0, 2587, ⟨2, 0, 1, 2, 0, 1⟩⟩
def extra := VerifiedResources.factoryDemand factories

theorem admitted : ReservationAdmission.parentFits
    (QParamSpecSys.PrimitiveServiceGroups.groups timing program.env extra raw) parent = true := by
  rw [QParamSpecSys.PrimitiveServiceGroups.parent_eq]
  decide +kernel

theorem short_window_refused : ReservationAdmission.parentFits
    (QParamSpecSys.PrimitiveServiceGroups.groups timing program.env extra raw)
    {parent with finishNs := 2586} = false := by
  rw [QParamSpecSys.PrimitiveServiceGroups.parent_eq]
  decide +kernel

theorem low_classical_refused : ReservationAdmission.parentFits
    (QParamSpecSys.PrimitiveServiceGroups.groups timing program.env extra raw)
    {parent with profile := {parent.profile with classicalBitsPerUs := 1}} = false := by
  rw [QParamSpecSys.PrimitiveServiceGroups.parent_eq]
  decide +kernel

theorem duplicate_gate_is_charged : ReservationAdmission.parentFits
    (QParamSpecSys.PrimitiveServiceGroups.groups timing program.env extra
      (raw ++ [raw[1]'(by decide +kernel)])) parent = false := by
  rw [QParamSpecSys.PrimitiveServiceGroups.parent_eq]
  decide +kernel

theorem registry_is_primitive :
    (QParamSpecSys.PrimitiveServiceGroups.registry
      timing program.witness specFields extra raw).isPrimitive = true :=
  QParamSpecSys.PrimitiveServiceGroups.registry_primitive _ _ _ _ _

#verify_clean admitted
#verify_clean short_window_refused
#verify_clean low_classical_refused
#verify_clean duplicate_gate_is_charged
#verify_clean registry_is_primitive
end FormalRV.Examples.ScalableResourceBounds.PrimitiveServiceGroups
