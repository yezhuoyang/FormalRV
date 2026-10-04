import FormalRV.Examples.GE2021Round.LeafProtocol
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly
import FormalRV.QParamSpecSys.Execution.ProtocolBandValidity

/-! Every routing authorization and syndrome record is checked by the existing protocol
interpreter in local pieces. The final decoder must consume the completed syndrome. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.borrowedAssembly.progressFile "compiler/_scratch/resource-review/ge2021-round-protocol.txt"

theorem decoder_step : Protocol.step timing program.env protocol_leaf.final LeafInput.decoder =
    some (ProtocolDecoderAssembly.decoded timing program.env protocol_leaf.final LeafInput.decoder) := by
  refine ProtocolDecoderAssembly.step timing program.env protocol_leaf.final LeafInput.decoder
    (.lit 1) rfl (by decide +kernel)
    (ProtocolBandValidity.single program.env ⟨.lit 0, .lit 727, .syndrome⟩ (by decide +kernel))
    ?_ (by decide +kernel) rfl rfl ?_ (by decide +kernel)
  · have covered := ProtocolDecoderAssembly.record_range protocol_leaf.final.records .syndrome 0 728
      (ProtocolSSA.run_unique protocol_leaf.run (by decide +kernel)) (by decide +kernel)
      (by
        have bounds : protocol_leaf.final.records.all (fun record ↦ decide
            (record.key.1 = .syndrome ∧ 0 ≤ record.key.2 ∧ record.key.2 < 0 + 728)) = true := by
          decide +kernel
        simpa only [List.all_eq_true, decide_eq_true_eq] using bounds)
    exact covered.symm
  · have ready : protocol_leaf.final.records.all (fun record ↦ decide
        (record.readyAt ≤ 353800)) = true := by decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using ready

def protocol_execution : ProtocolAssembly.Execution timing program.env ops (Protocol.initial []) where
  final := ProtocolDecoderAssembly.decoded timing program.env protocol_leaf.final LeafInput.decoder
  run := by
    change Protocol.run timing program.env raw _ = _
    rw [LeafInput.partition, Protocol.run_append, protocol_leaf.run, Option.bind_some]
    simp only [Protocol.run, decoder_step, Option.bind_some]

theorem protocol_checked : (Protocol.check timing program.env [] (Materialize.asProgram ops)).isSome =
    true := by
  rw [ProtocolAssembly.closed timing program.env ops protocol_execution
    (ProtocolDecoderAssembly.complete _ _ _ _)]
  rfl

#verify_clean protocol_execution
#verify_clean protocol_checked
end FormalRV.Examples.GE2021Round.Resource
