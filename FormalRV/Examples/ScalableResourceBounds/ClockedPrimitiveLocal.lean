import FormalRV.Examples.ScalableResourceBounds.PrimitiveLocalParts
import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract

/-! A delayed, source-level opaque call with released ancillas. The new source is independently
admitted, while its local storage proof is reused from the original call at arbitrary epochs.
The primitive finish and whole-call return remain distinct resource boundaries. -/
namespace FormalRV.Examples.ScalableResourceBounds.ClockedPrimitiveLocal
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_operation_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/clocked_primitive_local.sysprog"

noncomputable def shifted (epoch : Nat) :=
  ClockLifetimeContract.shift PrimitiveLocalParts.localProof.storage epoch

theorem every_epoch_peak (epoch : Nat) : (shifted epoch).ledger.peak = 3 :=
  (ClockLifetimeContract.shift_peak PrimitiveLocalParts.localProof.storage epoch).trans
    PrimitiveLocalParts.local_peak_and_returns.1

theorem every_epoch_returns (epoch : Nat) :
    (shifted epoch).ledger.live.map Lifetimes.Lease.key = [(Reg.data, 0)] :=
  (ClockLifetimeContract.shift_keys PrimitiveLocalParts.localProof.storage epoch).trans
    PrimitiveLocalParts.local_peak_and_returns.2

theorem actual_ops : raw = PrimitiveLocalParts.raw.map (ClockTranslation.operation program.env 321) := by
  decide +kernel

noncomputable def reused : CallLifetimeContract.Certificate timing program.env
    PrimitiveLocalParts.specFields "preparePulse" 321 1921 raw := by
  rw [actual_ops]
  exact shifted 321

theorem actual_peak : reused.ledger.peak = 3 := every_epoch_peak 321
theorem actual_returns : reused.ledger.live.map Lifetimes.Lease.key = [(Reg.data, 0)] :=
  every_epoch_returns 321

theorem physical_and_opaque : TextResourceAudit.ScheduledMatches certificate 3 1896 ∧
    source_services.memory.final.peak = 3 ∧
    source_services.memory.final.outside.live.map Lifetimes.Lease.busyUntil = [1921] := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    1 ≤ candidate.ledger.peak ∧ 1301 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem empty_clock_not_invented :
    ClockTranslation.memory 321 (Lifetimes.initial [(Reg.data, 0)]) ≠
      Lifetimes.initial [(Reg.data, 0)] := by decide +kernel

theorem empty_run_retains_earlier_readiness :
    Lifetimes.run timing program.env [] (Lifetimes.initial [(Reg.data, 0)]) =
      some (Lifetimes.initial [(Reg.data, 0)]) := rfl

#verify_clean shifted
#verify_clean every_epoch_peak
#verify_clean every_epoch_returns
#verify_clean actual_ops
#verify_clean reused
#verify_clean actual_peak
#verify_clean actual_returns
#verify_clean physical_and_opaque
#verify_clean every_schedule
#verify_clean empty_clock_not_invented
#verify_clean empty_run_retains_earlier_readiness
end FormalRV.Examples.ScalableResourceBounds.ClockedPrimitiveLocal
