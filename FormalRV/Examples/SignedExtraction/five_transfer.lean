import FormalRV.Compile.Extraction.SignedExtraction
import FormalRV.Compile.Extraction.ExtractionDecoderResources
import FormalRV.Compile.Extraction.ExtractionStorage
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.Examples.SignedExtraction.five_transferSource

/-!
# Signed extraction with a transfer-limited decoder for the five-qubit code

This module certifies the scheduled resources of `FormalRV/Examples/SignedExtraction/five_transfer.sysprog`, reads
its compiler input from `five_transfer.qec`, and runs the storage and signed-extraction checkers on the emitted
operations (`storage_checked`, `source_checked`, `hand_observation`, `allocation_ssa`, `record_ssa`). It then checks
the decoder: its kind and eight-bit read (`decoder_kind`, `eight_bits`), that every measurement is charged
(`source_charges_every_measurement`), the duration floor and exact decoder cost (`source_linked_duration_floor`,
`exact_decoder_cost`), and that the checker refuses an insufficient or zero transfer, a missing record and wrong
rounds (`insufficient_transfer_refused`, `zero_transfer_refused`, `missing_record_refused`, `wrong_rounds_refused`).
-/

namespace FormalRV.Examples.SignedExtraction.five_transfer
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/SignedExtraction/five_transfer.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/SignedExtraction/five_transfer.qec"

def source := (ArtifactRead.target sourceText).get (by decide +kernel)
def dataOps := raw.take (raw.length - 1)
def decoder : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

def request := (DirectExtraction.read source).get (by decide +kernel)

theorem storage_checked : ExtractionStorage.check code program.env request raw = true := by
  decide +kernel

theorem source_read : ArtifactRead.target sourceText = some source := by decide +kernel

theorem source_checked : SignedExtraction.check source code timing program.env
    dataOps decoder raw = true := by decide +kernel

def quantum_branch := SignedExtraction.checked_branch source_checked

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 27360 := by
  decide +kernel

theorem allocation_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  exact ExtractionStorage.allocation_ssa storage_checked

theorem record_ssa :
    (raw.flatMap (fun op ↦ Protocol.recordKeys program.env op.writes)).Nodup :=
  ExtractionStorage.record_ssa storage_checked

theorem parameter_scope : ParameterScope.checkFile program.params program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean source_read
#verify_clean source_checked
#verify_clean quantum_branch
#verify_clean hand_observation
#verify_clean allocation_ssa
#verify_clean storage_checked
#verify_clean record_ssa
#verify_clean parameter_scope
#verify_clean every_service
theorem decoder_kind : decoder.kind = .decodeSyndromeInput (.lit 2) (.lit 4000) := by
  decide +kernel

theorem source_charges_every_measurement :
    bandBits program.env decoder.reads + bandBits program.env decoder.writes =
      (dataOps.filter ExtractionMeasurementCount.measured).length :=
  ExtractionDecoderResources.measured_payload source_checked

theorem eight_bits : bandBits program.env decoder.reads = 8 := by decide +kernel

theorem source_linked_duration_floor :
    DecoderInputTime.finish (dataOps.filter ExtractionMeasurementCount.measured).length
      supply.classicalBitsPerUs timing.decoderLatencyNs ≤
        opHoldNsAt timing program.env decoder.kind :=
  ExtractionDecoderResources.source_transfer_lower source_checked region
    (by decide +kernel) decoder_kind (by decide +kernel)

theorem exact_decoder_cost :
    DecoderInputTime.finish 8 supply.classicalBitsPerUs timing.decoderLatencyNs = 5500 ∧
      opHoldNsAt timing program.env decoder.kind = 5500 := by decide +kernel

theorem insufficient_transfer_refused :
    MachineContract.check timing program.env supply region.ledger.peak
      (ops.map fun op ↦ match op.kind with
        | .decodeSyndromeInput r _ => {op with kind := .decodeSyndromeInput r (.lit 3000)}
        | _ => op) (VerifiedResources.factoryDemand factories) = false := by decide +kernel

theorem zero_transfer_refused :
    DirectExtraction.decoderMatches program.env request
      {decoder with kind := .decodeSyndromeInput (.lit 2) (.lit 0)} = false := by decide +kernel

theorem missing_record_refused :
    DirectExtraction.decoderMatches program.env request
      {decoder with reads := [⟨.lit 0, .lit 6, .syndrome⟩]} = false := by decide +kernel

theorem wrong_rounds_refused :
    DirectExtraction.decoderMatches program.env request
      {decoder with kind := .decodeSyndromeInput (.lit 1) (.lit 4000)} = false := by decide +kernel

#verify_clean decoder_kind
#verify_clean source_charges_every_measurement
#verify_clean eight_bits
#verify_clean source_linked_duration_floor
#verify_clean exact_decoder_cost
#verify_clean insufficient_transfer_refused
#verify_clean zero_transfer_refused
#verify_clean missing_record_refused
#verify_clean wrong_rounds_refused
end FormalRV.Examples.SignedExtraction.five_transfer
