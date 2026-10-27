import FormalRV.Compile.Extraction.SignedExtraction
import FormalRV.Compile.Extraction.ExtractionStorage
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.Examples.SignedExtraction.five_negativeSource

/-!
# Signed syndrome extraction for the five-qubit code with negative stabilizers

This module certifies the scheduled resources of `FormalRV/Examples/SignedExtraction/five_negative.sysprog`,
reads its compiler input from `five_negative.qec`, and checks the compiled extraction: `storage_checked` and
`source_checked` run the storage and signed-extraction checkers on the emitted operations and decoder, and
`hand_observation` matches the certificate against the hand-observed peak and duration. It derives SSA
allocation and records (`allocation_ssa`, `record_ssa`), the parameter scope (`parameter_scope`), and
`every_service`, which keeps the load on every machine axis within capacity at all times. The code block comes
from `five_negativeSource`.
-/

namespace FormalRV.Examples.SignedExtraction.five_negative
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/SignedExtraction/five_negative.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/SignedExtraction/five_negative.qec"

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

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 23360 := by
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
end FormalRV.Examples.SignedExtraction.five_negative
