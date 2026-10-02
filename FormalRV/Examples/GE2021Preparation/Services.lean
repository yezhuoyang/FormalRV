import FormalRV.Examples.GE2021Preparation.ServiceGates
import FormalRV.Examples.GE2021Preparation.ServiceFactories
import FormalRV.Examples.GE2021Preparation.ServiceDecoders
import FormalRV.Examples.GE2021Preparation.ServiceClassical
import FormalRV.Examples.GE2021Preparation.ServiceRouting
import FormalRV.Examples.GE2021Preparation.ServiceAncilla

/-! All six shared services of the actual large schedule, using the existing chronological
sweep and carrying active reservations across chunk boundaries. This does not discharge
the separate qubit-lifetime, routing-ticket and decoding-record admission obligations. -/
namespace FormalRV.Examples.GE2021Preparation.Services
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData ServiceSweepChunks
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem checked (axis : MachineContract.Axis) :
    ServiceSweep.run (MachineContract.capacity supply axis)
      (claims timing program.env (MachineContract.weight timing program.env axis) ops) 0 [] =
      true := by
  cases axis with
  | gates => exact ServiceGates.checked
  | factories => exact ServiceFactories.checked
  | decoders => exact ServiceDecoders.checked
  | classical => exact ServiceClassical.checked
  | routing => exact ServiceRouting.checked
  | ancilla => exact ServiceAncilla.checked

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis)
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := all_times _ _ _ _ _ (checked axis) time

#verify_clean checked
#verify_clean all_services
end FormalRV.Examples.GE2021Preparation.Services
