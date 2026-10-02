import FormalRV.Examples.ScheduledExtraction.Codes

namespace FormalRV.Examples.ScheduledExtraction.lp2_parallel
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Circuit
open FormalRV.Compile.SystemExtraction
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/ScheduledExtraction/lp2_parallel.sysprog"

abbrev code := lp2.code
def round (j : Nat) := (raw.drop (34 * j)).take 34
def placement (j : Nat) : Placement := ⟨6*j, 4*j, 4*j⟩

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 14 17400 := by
  decide +kernel

theorem every_execution_round : ∀ j ∈ List.range 2,
    FormalRV.Compile.ScheduledExtraction.check code program.env (placement j) (round j) = true := by
  decide +kernel

theorem execution_measures_source : ∀ j ∈ List.range 2,
    Round.measuredDataObs (code.n + code.hx.length + code.hz.length) code.n
      ((decodeRound program.env code.n (placement j)
        (FormalRV.Compile.ScheduledExtraction.executionOrder program.env (round j))).getD []) =
          code.toStabilizers := by
  intro j hj
  exact FormalRV.Compile.ScheduledExtraction.execution_measures_code
    (every_execution_round j hj) (by decide +kernel)

theorem lexical_scope : ParameterScope.checkFile [] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem syndrome_ssa :
    (raw.flatMap (fun op ↦ Protocol.recordKeys program.env op.writes)).Nodup := by
  decide +kernel

theorem ancilla_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  decide +kernel

theorem all_machine_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean hand_observation
#verify_clean every_execution_round
#verify_clean execution_measures_source
#verify_clean lexical_scope
#verify_clean syndrome_ssa
#verify_clean ancilla_ssa
#verify_clean all_machine_services
end FormalRV.Examples.ScheduledExtraction.lp2_parallel
