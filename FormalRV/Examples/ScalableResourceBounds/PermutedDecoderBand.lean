import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! A fully admitted text example with a nonzero record base and reversed producer order.
The 2600 ns causal lower bound equals the concrete upper bound under this varied machine. -/
namespace FormalRV.Examples.ScalableResourceBounds.PermutedDecoderBand
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/permuted_decoder_band.sysprog"

def extraction : ProtocolAssembly.Execution timing program.env (raw.take 2) (Protocol.initial []) := by
  protocol_run_by_parts
def decoder := raw[2]'(by decide +kernel)
def afterDecode := ProtocolDecoderAssembly.decoded timing program.env extraction.final decoder

theorem exact_band : (Protocol.recordKeys program.env decoder.reads).Perm
    (extraction.final.records.map Protocol.Record.key) := by decide +kernel

theorem reused_decoder : Protocol.step timing program.env extraction.final decoder = some afterDecode :=
  ProtocolDecoderAssembly.step timing program.env extraction.final decoder (.lit 1)
    (by rfl) (by decide +kernel) (by decide +kernel) exact_band
    (by decide +kernel) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel)

theorem observations : TextResourceAudit.ScheduledMatches certificate 2 2600 := by decide +kernel

theorem every_retiming (schedule : SourceScheduleBounds.Retiming program.env raw)
    {body : SysProg} (candidate : VerifiedResources.Certificate timing program.env supply
      factories 2 body) (same : candidate.ops = schedule.ops) :
    2 ≤ candidate.ledger.peak ∧
      2600 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule schedule candidate same

theorem before_measurement_refused : Protocol.step timing program.env extraction.final
    {decoder with startAt := ⟨.lit 899, .ns⟩} = none := by decide +kernel

theorem missing_record_not_complete : Protocol.complete
    ((Protocol.step timing program.env extraction.final
      {decoder with reads := [⟨.lit 11, .lit 11, .syndrome⟩]}).get (by decide +kernel)) = false := by
  decide +kernel

theorem duplicate_producer_refused : WholeTraceSSA.check program.env
    (raw ++ [raw[0]'(by decide +kernel)]) = false := by cbv

#verify_clean extraction
#verify_clean exact_band
#verify_clean reused_decoder
#verify_clean observations
#verify_clean every_retiming
#verify_clean before_measurement_refused
#verify_clean missing_record_not_complete
#verify_clean duplicate_producer_refused
end FormalRV.Examples.ScalableResourceBounds.PermutedDecoderBand
