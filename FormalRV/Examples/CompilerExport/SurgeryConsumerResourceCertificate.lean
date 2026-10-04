import FormalRV.QParamSpecSys.Certificate.StructuredResources

/-!
The complete actual R2 Steane surgery and conditional-frame trace, checked by the existing
resource interpreters. The concrete consumer additionally has completed decoding for every
actual input record; this is stronger than generic raw algorithm-record readiness.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys

#sys_roundtrip "compiler/examples/checked_consumer.sysprog"
sys_def emitted from "compiler/examples/checked_consumer.sysprog"

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def timing : SysParams := ⟨5, 7, 11, 3, 13, 17, 19, 23⟩
def supply : MachineContract.Supply := ⟨15, 0, 1, 1, 1059, 385, 2000⟩

def ops : List SysOp :=
  (Materialize.materialize 512 emitted.witness emitted.gadgets emitted.body).getD []

def finalLedger : Lifetimes.Ledger :=
  (Lifetimes.run timing emitted.env ops (Lifetimes.initial (VerifiedResources.dataInputs 7))).getD
    (Lifetimes.initial (VerifiedResources.dataInputs 7))

def region : VerifiedResources.Certificate timing emitted.env supply [] 7
    (Materialize.asProgram ops) where
  ops := ops
  exactTrace := Materialize.flatten_asProgram ops
  supportedTrace := by decide +kernel
  factoryContracts := by decide +kernel
  ledger := finalLedger
  lifetime := by decide +kernel
  protocol := by decide +kernel
  returned := by decide +kernel
  capacity := by decide +kernel

def certificate : StructuredResources.FileCertificate timing supply [] emitted where
  totals := ⟨.lit 7, .lit 25, .lit 19, .lit 19⟩
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := 512
  ops := ops
  materialized := by decide +kernel
  region := region
  bounds := by decide +kernel

theorem physical_peak : finalLedger.peak = 15 := by decide +kernel
theorem all_temporary_qubits_returned : finalLedger.live.length = 7 := by decide +kernel
theorem all_instructions_counted : ops.length = 198 := by decide +kernel

theorem inferred_supply :
    MachineContract.requiredSupply timing emitted.env finalLedger.peak ops
      (VerifiedResources.factoryDemand []) = supply := by decide +kernel

/-- The consumer and incoming state are selected from the same materialized program. -/
def consumer : SysOp := (ops[196]?).get (by decide +kernel)

def beforeConsumer : Protocol.State :=
  (Protocol.run timing emitted.env (ops.take 196) (Protocol.initial [])).getD
    (Protocol.initial [])

theorem exact_consumer : ops[196]? = some consumer ∧
    consumer.kind = .pauliFrameUpdate ∧
    Time.toNs emitted.env consumer.startAt = 1385 ∧
    Protocol.recordKeys emitted.env consumer.reads = [(.c, 4), (.c, 5)] := by
  decide +kernel

theorem protocol_before_consumer :
    Protocol.run timing emitted.env (ops.take 196) (Protocol.initial []) =
      some beforeConsumer := by decide +kernel

/-- Every actual frame input was decoded before this particular consumer begins. -/
theorem consumer_inputs_decoded :
    (Protocol.recordKeys emitted.env consumer.reads).all (fun key ↦
      beforeConsumer.records.any fun record ↦ record.key == key &&
        record.readyAt ≤ Time.toNs emitted.env consumer.startAt &&
        record.decodedAt.any (fun finish ↦ finish ≤ Time.toNs emitted.env consumer.startAt)) =
      true := by decide +kernel

theorem trace_finishes_at :
    (ops.map (fun op ↦ Time.toNs emitted.env op.startAt +
      opHoldNsAt timing emitted.env op.kind)).foldl max 0 = 1408 := by decide +kernel

#verify_clean region
#verify_clean certificate
#verify_clean physical_peak
#verify_clean all_temporary_qubits_returned
#verify_clean all_instructions_counted
#verify_clean inferred_supply
#verify_clean exact_consumer
#verify_clean protocol_before_consumer
#verify_clean consumer_inputs_decoded
#verify_clean trace_finishes_at

end FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate
