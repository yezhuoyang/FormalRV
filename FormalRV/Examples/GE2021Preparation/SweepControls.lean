import FormalRV.QParamSpecSys.Services.ServiceSweepChunks
import FormalRV.Examples.GE2021Preparation.ChunkInputs

/-! Capacity checks span literal chunk boundaries on the same text inputs audited by ftq_vm.
ChunkInputs separately supplies their complete qubit, SSA and protocol admission certificates. -/
namespace FormalRV.Examples.GE2021Preparation.SweepControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys ServiceSweepChunks ChunkInputs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def linearWeight := MachineContract.weight Linear.timing Linear.program.env .ancilla
def overlapWeight := MachineContract.weight Overlap.timing Overlap.program.env .ancilla

theorem requests_fit :
    ServiceSweep.run 3 (claims Linear.timing Linear.program.env linearWeight Linear.ops) 0 [] =
      true := by sys_check_service_operations

theorem requests_fit_candidates :
    ServiceSweep.run 3 (claims Linear.timing Linear.program.env linearWeight Linear.ops) 0 [] =
      true := by
  sys_check_service_operations candidates
    [(25200, [(25600, 3)]), (25600, [(26000, 3)]), (25600, [(26000, 3)])]

theorem requests_fit_profiles :
    ServiceSweep.run 3 (claims Linear.timing Linear.program.env linearWeight Linear.ops) 0 [] =
      true := by
  sys_check_service_operations candidates
    [(25200, [(25600, 3)]), (25600, [(26000, 3)]), (25600, [(26000, 3)])]
    with_profiles_from "FormalRV/Examples/GE2021Preparation/chunk_linear.profiles.json"

theorem requests_all_times (time : Nat) :
    Laws.loadAt linearWeight (MachineContract.traceWindows Linear.timing Linear.program.env
      Linear.ops) time ≤ 3 := all_times _ _ _ _ _ requests_fit time

-- The 64th request spans [25200,25600); the 65th starts at 25400. Peak is six, not three.
theorem crossing_fit :
    ServiceSweep.run 6 (claims Overlap.timing Overlap.program.env overlapWeight Overlap.ops) 0 [] =
      true := by sys_check_service_operations

theorem crossing_load :
    Laws.loadAt overlapWeight (MachineContract.traceWindows Overlap.timing Overlap.program.env
      Overlap.ops) 25400 = 6 := by decide +kernel

theorem crossing_over_capacity :
    ¬ (∀ time, Laws.loadAt overlapWeight
      (MachineContract.traceWindows Overlap.timing Overlap.program.env Overlap.ops) time ≤ 5) := by
  intro bounded
  have atBoundary := bounded 25400
  rw [crossing_load] at atBoundary
  omega

#verify_clean requests_fit
#verify_clean requests_fit_candidates
#verify_clean requests_fit_profiles
#verify_clean requests_all_times
#verify_clean crossing_fit
#verify_clean crossing_load
#verify_clean crossing_over_capacity
end FormalRV.Examples.GE2021Preparation.SweepControls
