import FormalRV.Compile.System.Physical.SystemGuardRead
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Compiler-helper output: the chosen path pays for the selector even if the body is skipped.
Both explicit path artifacts have canonical resource certificates. Admission of arbitrary
retained guards still requires a general branch-plan and ownership construction. -/
namespace FormalRV.Examples.GuardedInstrument.GuardRead
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace Taken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardedInstrument/guard_read_taken.sysprog"
end Taken

namespace Skipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardedInstrument/guard_read_skipped.sysprog"
end Skipped

def arena : SystemEncoder.Block 0 := ⟨.data, 0⟩
def selector := Taken.ops.get ⟨3, by decide +kernel⟩

theorem selector_shape : selector =
    SystemGuardRead.operation [⟨.lit 0, .lit 0, .c⟩] ⟨.lit 4000, .ns⟩ := rfl

theorem selector_source : SystemSelectors.check Taken.program.env none
    [.bits .cRec ⟨.lit 0, .lit 1⟩ 0] selector.reads = true := by decide +kernel

theorem both_paths_charge_selector : Skipped.ops.get ⟨3, by decide +kernel⟩ = selector := rfl

theorem hand_resources :
    TextResourceAudit.ScheduledMatches Taken.certificate 2 6500 ∧
    TextResourceAudit.ScheduledMatches Skipped.certificate 2 4500 := by decide +kernel

theorem selector_quantum_identity (offset : Nat)
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    SystemPhysicalInstrument.leaf arena Taken.program.env offset selector state = .ok [state] :=
  SystemGuardRead.identity arena Taken.program.env [⟨.lit 0, .lit 0, .c⟩] ⟨.lit 4000, .ns⟩
    (by decide +kernel) (by decide +kernel) offset state

theorem bandwidth_formula (latency capacity : Nat) (positive : 0 < latency) :
    MachineContract.weight { Taken.timing with frameUpdateNs := latency }
      Taken.program.env .classical selector ≤ capacity ↔ 1000 ≤ capacity * latency :=
  SystemGuardRead.bandwidth_iff { Taken.timing with frameUpdateNs := latency }
    Taken.program.env [⟨.lit 0, .lit 0, .c⟩] ⟨.lit 4000, .ns⟩ capacity positive

theorem insufficient_bandwidth_refused :
    MachineContract.check Skipped.timing Skipped.program.env
      { Skipped.supply with classicalBitsPerUs := 1 } 2 Skipped.ops = false := by decide +kernel

theorem early_selector_refused :
    Protocol.run Skipped.timing Skipped.program.env
      (Skipped.ops.take 3 ++ [{ selector with startAt := ⟨.lit 3999, .ns⟩ }])
      (Protocol.initial []) = none := by decide +kernel

theorem missing_decoder_refused :
    Protocol.run Skipped.timing Skipped.program.env (Skipped.ops.take 2 ++ [selector])
      (Protocol.initial []) = none := by decide +kernel

theorem empty_selector_skips (body : SysProg)
    (calls : SystemInstrument.Calls (Matrix (Fin 4) (Fin 4) ℂ))
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    SystemInstrument.run (SystemPhysicalInstrument.leaf arena) calls Taken.program.env 0
      (.seq (.op (SystemGuardRead.operation [] ⟨.lit 0, .ns⟩))
        (.guard [⟨.lit 1, .lit 0, .c⟩] body)) state = .ok [state] := by
  change FormalRV.QParamPPM.Instrument.follow
    (SystemPhysicalInstrument.leaf arena Taken.program.env 0
      (SystemGuardRead.operation [] ⟨.lit 0, .ns⟩) state) _ = _
  rw [SystemGuardRead.identity arena Taken.program.env [] ⟨.lit 0, .ns⟩
    (by decide +kernel) (by decide +kernel)]
  rfl

#verify_clean selector_shape
#verify_clean selector_source
#verify_clean both_paths_charge_selector
#verify_clean hand_resources
#verify_clean selector_quantum_identity
#verify_clean bandwidth_formula
#verify_clean insufficient_bandwidth_refused
#verify_clean early_selector_refused
#verify_clean missing_decoder_refused
#verify_clean empty_selector_skips

end FormalRV.Examples.GuardedInstrument.GuardRead
