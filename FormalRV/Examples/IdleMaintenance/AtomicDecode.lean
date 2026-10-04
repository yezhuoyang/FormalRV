import FormalRV.Compile.System.Physical.SystemDecode
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

namespace FormalRV.Examples.IdleMaintenance.AtomicDecode
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/atomic_decode.sysprog"

def arena : SystemEncoder.Block 2 := ⟨.data, 0⟩
def source : FormalRV.QParamQEC.Syntax.Stmt :=
  .decode (.lit 2) (some (.cRec, ⟨.lit 7, .lit 11⟩))
def decoder := ops.get ⟨4, by decide +kernel⟩

theorem linked : SystemDecode.checkStatement arena program.env source decoder = true := by
  decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 6000 := by
  decide +kernel

theorem preserves (offset : Nat)
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 16) (Fin 16) ℂ)) :
    SystemPhysicalInstrument.leaf arena program.env offset decoder state = .ok [state] :=
  SystemDecode.checked_execution arena program.env (.lit 2) .cRec ⟨.lit 7, .lit 11⟩
    decoder linked offset state

theorem bandwidth_exact (latency bandwidth : Nat) (positive : 0 < latency) :
    MachineContract.ratePerUs (Protocol.recordKeys program.env decoder.reads).length latency ≤
      bandwidth ↔ 4000 ≤ bandwidth * latency :=
  SystemDecode.source_bandwidth_iff arena program.env (.lit 2) .cRec ⟨.lit 7, .lit 11⟩
    decoder linked latency bandwidth positive

theorem mutations_refused :
    SystemDecode.checkStatement arena program.env source
      { decoder with kind := .decodeSyndrome (.lit 3) } = false ∧
    SystemDecode.checkStatement arena program.env source
      { decoder with reads := [⟨.lit 7, .lit 9, .c⟩] } = false ∧
    SystemDecode.checkStatement arena program.env source
      { decoder with reads := [⟨.lit 7, .lit 10, .syndrome⟩] } = false ∧
    SystemDecode.checkStatement arena program.env source
      { decoder with adaptive := true } = false := by decide +kernel

theorem reduced_bandwidth_refused : MachineContract.check timing program.env
    { supply with classicalBitsPerUs := 1 } 4 ops = false := by decide +kernel

#verify_clean linked
#verify_clean hand_observation
#verify_clean preserves
#verify_clean bandwidth_exact
#verify_clean mutations_refused
#verify_clean reduced_bandwidth_refused

end FormalRV.Examples.IdleMaintenance.AtomicDecode
