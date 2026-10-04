import FormalRV.Compile.Extraction.SignedExtraction
import FormalRV.Compile.Extraction.ExtractionStorage
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! The paper extraction helper, re-emitted by the actual R2 compiler. The source declares
the nine-qubit surface code. Quantum branch meaning, decoder linkage, historical SSA and
all machine capacities concern the same complete source/output trace.
-/
namespace FormalRV.Examples.PaperExtraction.Signed.One
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/PaperExtraction/Signed/one.sysprog"
sys_contract_fields machineInput "machine"
  from "FormalRV/Examples/PaperExtraction/Signed/one.machine"

theorem machine_input_agrees : machineInput.Perm machineFields := by decide +kernel

artifact_text_def sourceText from "FormalRV/Examples/PaperExtraction/Signed/one.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def dataOps := raw.take (raw.length - 1)
def decoder := raw[raw.length - 1]'(by decide +kernel)
def request := (DirectExtraction.read source).get (by decide +kernel)

theorem source_checked : SignedExtraction.check source code timing program.env
    dataOps decoder raw = true := by decide +kernel

def missingSign := dataOps.filter (fun op ↦ op.kind != .gate1q 3)

theorem missing_sign_refused : SignedExtraction.check source code timing program.env
    missingSign decoder (missingSign ++ [decoder]) = false := by decide +kernel

def quantum_branch := SignedExtraction.checked_branch source_checked

theorem storage_checked : ExtractionStorage.check code program.env request raw = true := by
  decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 10 25750 := by
  decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

theorem every_schedule_lower_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 9 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 9 ≤ candidate.ledger.peak ∧ 10000 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_operation_floor same finish ends decoder
    (List.getElem_mem (by decide +kernel))
  change 10000 ≤ finish at bound
  exact bound

#verify_clean source_surface
#verify_clean machine_input_agrees
#verify_clean source_checked
#verify_clean missing_sign_refused
#verify_clean quantum_branch
#verify_clean storage_checked
#verify_clean hand_observation
#verify_clean all_services
#verify_clean every_schedule_lower_bounds
end FormalRV.Examples.PaperExtraction.Signed.One
