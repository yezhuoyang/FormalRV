import FormalRV.QParamSpecSys.Decode.ProtocolAssembly
import FormalRV.QParamSpecSys.Commands.SharedSource

/-! The segmented protocol assembler on actual single-parameter text examples. These
controls keep routing latency, measurement readiness and decoder latency distinct, and
check that a successful prefix with an orphan syndrome is not a closed program. -/
namespace FormalRV.Examples.ScalableResourceBounds.ProtocolAssemblyControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
set_option sys.checkedFold.segmentItems 1

namespace Routing
sys_def_shared program from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
sys_trace ops := Materialize.materialize 16 program.witness program.gadgets program.body
def timing : SysParams := ⟨100, 200, 1000, 1000, 700, 2000, 5000, 50⟩
def execution : ProtocolAssembly.Execution timing program.env ops (Protocol.initial []) := by
  protocol_run_by_parts
theorem accepted : (Protocol.check timing program.env [] (Materialize.asProgram ops)).isSome =
    true := by rw [ProtocolAssembly.closed timing program.env ops execution (by decide +kernel)]; rfl
theorem late_route_refused : Protocol.run {timing with routeLatencyNs := 701}
    program.env ops (Protocol.initial []) = none := by decide +kernel
theorem missing_route_refused : Protocol.run timing program.env (ops.drop 1)
    (Protocol.initial []) = none := by decide +kernel
example : True := by
  fail_if_success
    have bad : ProtocolAssembly.Execution {timing with routeLatencyNs := 701}
        program.env ops (Protocol.initial []) := by protocol_run_by_parts
  trivial
#verify_clean execution
#verify_clean accepted
#verify_clean late_route_refused
#verify_clean missing_route_refused
end Routing

namespace Decoding
sys_def_shared program from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
sys_trace ops := Materialize.materialize 16 program.witness program.gadgets program.body
def timing : SysParams := ⟨100, 200, 1000, 1000, 1000, 1700, 5000, 50⟩
def execution : ProtocolAssembly.Execution timing program.env ops (Protocol.initial []) := by
  protocol_run_by_parts
theorem accepted : (Protocol.check timing program.env [] (Materialize.asProgram ops)).isSome =
    true := by rw [ProtocolAssembly.closed timing program.env ops execution (by decide +kernel)]; rfl
theorem late_decoder_refused : Protocol.run {timing with decoderLatencyNs := 1701}
    program.env ops (Protocol.initial []) = none := by decide +kernel
theorem early_read_refused : Protocol.run {timing with measureNs := 1001}
    program.env ops (Protocol.initial []) = none := by decide +kernel
theorem orphan_refused : Protocol.check timing program.env []
    (Materialize.asProgram (ops.take 1)) = none := by decide +kernel
#verify_clean execution
#verify_clean accepted
#verify_clean late_decoder_refused
#verify_clean early_read_refused
#verify_clean orphan_refused
end Decoding
end FormalRV.Examples.ScalableResourceBounds.ProtocolAssemblyControls
