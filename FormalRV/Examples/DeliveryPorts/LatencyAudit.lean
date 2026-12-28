import FormalRV.Examples.DeliveryPorts.Resources
import FormalRV.QParamSpecSys.Certificate.FactoryAdmission

/-!
# Factory hold-time corruption refused for emitted delivery files

This module reuses the actual compiler-emitted Steane T and CCZ files and their authored contracts.
`positive_controls` admits them, and `shortened_factory_holds_refused` shows that corrupting only
the machine hold is refused; output ports, workspace and factory contracts stay fixed.
-/

namespace FormalRV.Examples.DeliveryPorts.LatencyAudit

open FormalRV.QParamSpecSys

theorem positive_controls :
    TSerial.ops.all (VerifiedResources.factoryFits TSerial.timing (fun _ ↦ 0)
      TSerial.factories) = true ∧
    CCZSerial.ops.all (VerifiedResources.factoryFits CCZSerial.timing (fun _ ↦ 0)
      CCZSerial.factories) = true := by
  decide +kernel

/-- The pre-fix native compiler accepted this 100 ns / 500 ns discrepancy. -/
theorem shortened_factory_holds_refused :
    TSerial.ops.all (VerifiedResources.factoryFits
      { TSerial.timing with magicLatencyNs := 100 } (fun _ ↦ 0) TSerial.factories) = false ∧
    CCZSerial.ops.all (VerifiedResources.factoryFits
      { CCZSerial.timing with magicLatencyNs := 100 } (fun _ ↦ 0) CCZSerial.factories) = false := by
  decide +kernel

#verify_clean positive_controls
#verify_clean shortened_factory_holds_refused

end FormalRV.Examples.DeliveryPorts.LatencyAudit
