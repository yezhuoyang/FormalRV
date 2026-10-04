import FormalRV.Compile.System.Protocol.SystemMagicScope
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual compiler output, with symbolic address/clock checks and full finite-witness
resource certificates. Factory-state correctness is not inferred from resource admission. -/
namespace FormalRV.Examples.MagicScope.Fast
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/MagicScope/t_fast.sysprog"

def request : SysOp := match program.body with
  | .seq _ (.seq (.forRange _ _ _ _ (.seq (.op op) _)) _) => op
  | _ => {kind := .requestMagic 0, qubits := [], startAt := ⟨.lit 0, .ns⟩}

def retirement : SysOp := match program.body with
  | .seq _ (.seq (.forRange _ _ _ _ (.seq _ (.op op))) _) => op
  | _ => {kind := .releaseAncilla (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}

def env (n : Nat) : String → Nat := fun name ↦ if name = "rv_m" then n else 0
def iterationEnv (n i : Nat) : String → Nat := SystemInstrument.bind (env n) "rv_m_1" i

theorem output_address (n i : Nat) :
    Lifetimes.keysOf (iterationEnv n i) 1 request.qubits = [(Reg.anc, i)] := by
  change (List.range 1).map (fun j ↦ (Reg.anc, i + j)) ++ [] = _
  simp

theorem workspace_addresses (n i : Nat) :
    Lifetimes.workspaceKeys (iterationEnv n i) request =
      [(Reg.anc, n + i * 2), (Reg.anc, n + i * 2 + 1)] := by
  change (List.range (n + i * 2 + 1 + 1 - (n + i * 2))).map
    (fun j ↦ (Reg.anc, n + i * 2 + j)) ++ [] = _
  have width : n + i * 2 + 1 + 1 - (n + i * 2) = 2 := by omega
  simp [width, List.range_succ]

theorem exact_workspace_return (n i : Nat) :
    Lifetimes.releasedKeys (iterationEnv n i) retirement =
      Lifetimes.workspaceKeys (iterationEnv n i) request := rfl

theorem actual_times (n i : Nat) (positive : 0 < n) :
    i * 500 + request.startAt.toNs (iterationEnv n i) = 1000 + i * 500 ∧
    i * 500 + retirement.startAt.toNs (iterationEnv n i) = 1000 + (i + 1) * 500 := by
  change i * 500 + (1 - (1 - n)) * 1000 = _ ∧
    i * 500 + ((1 - (1 - n)) * 1000 + 500) = _
  have present : 1 - (1 - n) = 1 := by omega
  simp only [present, Nat.one_mul]
  constructor <;> omega

theorem factory_slot (n i : Nat) :
    MachineContract.weight timing (iterationEnv n i) .factories request = 1 := rfl

theorem factory_ancilla_bandwidth (n i : Nat) :
    MachineContract.weight timing (iterationEnv n i) .ancilla request = 4 := by
  change ((n + i * 2 + 1 + 1 - (n + i * 2)) * 1000 + 500 - 1) / 500 + 0 = 4
  have width : n + i * 2 + 1 + 1 - (n + i * 2) = 2 := by omega
  rw [width]

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 5 2500 := by decide +kernel

#verify_clean output_address
#verify_clean workspace_addresses
#verify_clean exact_workspace_return
#verify_clean actual_times
#verify_clean factory_slot
#verify_clean factory_ancilla_bandwidth
#verify_clean hand_resources
end FormalRV.Examples.MagicScope.Fast

namespace FormalRV.Examples.MagicScope.Slow
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/MagicScope/t_slow.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 6100 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.MagicScope.Slow

namespace FormalRV.Examples.MagicScope.CCZ
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/MagicScope/ccz.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 11 3700 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.MagicScope.CCZ
