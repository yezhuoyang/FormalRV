import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.QParamSpecSys.Decode.ProtocolAssembly

/-! Save the canonical encoder routing proof independently of caller assembly. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderProtocol
open FormalRV.System.SysProg QParamSpecSys EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def protocol : ProtocolAssembly.Execution Input.timing env operations ⟨[], [], 36800⟩ := by
  protocol_run_by_parts
theorem boundary : protocol.final.records = [] ∧ protocol.final.lastStart ≤ 1735720 := by decide +kernel

#verify_clean protocol
#verify_clean boundary
end FormalRV.Examples.GE2021PreparationShared.EncoderProtocol
