import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.Services.BandwidthVolume

namespace FormalRV.Examples.MachineParameters.Controls
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Use the same physical lifetime, protocol, factory, and service checker as the certificate. -/
def accepted (file : FormalRV.QParamSys.Parser.SysFile) (machine fields : List (String × Nat)) :=
  (do
    let timing ← HeaderTiming.read file.header
    let supply ← (MachineContract.supplyOf machine).toOption
    let totals ← file.totals
    let ops ← Materialize.materialize 4096 file.witness file.gadgets file.body
    let factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
    let _ ← VerifiedResources.certify timing file.env supply factories
      (totals.data.eval file.env) (Materialize.asProgram ops)
    pure ()).isSome

namespace qubit_capacity
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/qubit_capacity.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/qubit_capacity.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/qubit_capacity.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end qubit_capacity

namespace gate_slots
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/gate_slots.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/gate_slots.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/gate_slots.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end gate_slots

namespace factory_slots
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/factory_slots.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/factory_slots.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/factory_slots.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end factory_slots

namespace decoder_slots
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/decoder_slots.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/decoder_slots.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/decoder_slots.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end decoder_slots

namespace classical_fractional
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/classical_fractional.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/classical_fractional.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/classical_fractional.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end classical_fractional

namespace classical_submicrosecond
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/classical_submicrosecond.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/classical_submicrosecond.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/classical_submicrosecond.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end classical_submicrosecond

namespace classical_overlap
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/classical_overlap.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/classical_overlap.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/classical_overlap.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end classical_overlap

namespace classical_adjacent
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/classical_adjacent.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/classical_adjacent.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/classical_adjacent.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end classical_adjacent

namespace routing_fractional
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/routing_fractional.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/routing_fractional.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/routing_fractional.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end routing_fractional

namespace routing_submicrosecond
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/routing_submicrosecond.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/routing_submicrosecond.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/routing_submicrosecond.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end routing_submicrosecond

namespace routing_overlap
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/routing_overlap.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/routing_overlap.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/routing_overlap.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end routing_overlap

namespace routing_adjacent
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/routing_adjacent.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/routing_adjacent.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/routing_adjacent.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end routing_adjacent

namespace ancilla_fractional
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/ancilla_fractional.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_fractional.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_fractional.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end ancilla_fractional

namespace ancilla_submicrosecond
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/ancilla_submicrosecond.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_submicrosecond.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_submicrosecond.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end ancilla_submicrosecond

namespace ancilla_overlap
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/ancilla_overlap.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_overlap.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_overlap.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end ancilla_overlap

namespace ancilla_adjacent
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/ancilla_adjacent.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_adjacent.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_adjacent.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end ancilla_adjacent

namespace classical_decode_batch
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/classical_decode_batch.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/classical_decode_batch.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/classical_decode_batch.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end classical_decode_batch

namespace gate1_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/gate1_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/gate1_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/gate1_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end gate1_latency

namespace gate2_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/gate2_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/gate2_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/gate2_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end gate2_latency

namespace measure_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/measure_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/measure_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/measure_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end measure_latency

namespace ancilla_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/ancilla_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/ancilla_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end ancilla_latency

namespace routing_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/routing_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/routing_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/routing_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end routing_latency

namespace decoder_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/decoder_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/decoder_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/decoder_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end decoder_latency

namespace magic_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/magic_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/magic_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/magic_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end magic_latency

namespace frame_latency
sys_def referenceProgram from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
sys_contract_fields referenceMachine "machine"
  from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
sys_contract_fields referenceFields "spec"
  from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
theorem valid_reference_accepted :
    accepted referenceProgram referenceMachine referenceFields = true := by decide +kernel
#verify_clean valid_reference_accepted
sys_def program from "FormalRV/Examples/MachineParameters/controls/frame_latency.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/MachineParameters/controls/frame_latency.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/MachineParameters/controls/frame_latency.sysprog"
theorem parameter_violation_refused : accepted program machine fields = false := by
  decide +kernel
#verify_clean parameter_violation_refused
end frame_latency

end FormalRV.Examples.MachineParameters.Controls
