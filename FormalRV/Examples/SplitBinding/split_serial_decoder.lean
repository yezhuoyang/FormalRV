import FormalRV.Compile.Admission.QecSplitBinding
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput
import FormalRV.QParamSpecSys.Materialize.ParameterScope

namespace FormalRV.Examples.SplitBinding.split_serial_decoder
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/SplitBinding/split_serial_decoder.sysprog"
sys_contract_fields machineInput "machine"
  from "FormalRV/Examples/SplitBinding/split_serial_decoder.machine"
sys_specification_input specificationInput
  from "FormalRV/Examples/SplitBinding/split_serial_decoder.sysspec"
  against "FormalRV/Examples/SplitBinding/split_serial_decoder.sysprog"
artifact_text_def qecText from "FormalRV/Examples/SplitBinding/split_serial_decoder.qec"
artifact_qec_def source := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def protocol := (TranslationValidation.read source.body).get (by decide +kernel)

theorem source_protocol : protocol.check code source.mergedDecls {} = true := by decide +kernel

def carrier : Site := .ancAt (.lit 0)
def binding : QecSplitBinding.Binding Site :=
  ⟨some protocol.merged.mname, protocol.target, carrier⟩

theorem split_binding : QecSplitBinding.close (some binding) (some protocol.split) =
    some (binding, none) :=
  QecSplitBinding.checked_protocol carrier protocol code source.mergedDecls {} source_protocol

def splitOp := (raw.find? (fun op ↦ op.kind == .measure 1 && op.qubits == [carrier])).get
  (by decide +kernel)
def releaseOp := (raw.find? (fun op ↦ op.kind == .releaseAncilla (.lit 1) &&
  op.qubits == [carrier])).get (by decide +kernel)

theorem exact_carrier : splitOp.qubits = [binding.payload] ∧
    releaseOp.qubits = [binding.payload] := by decide +kernel

theorem release_after_split : splitOp.startAt.toNs program.env +
    opHoldNsAt timing program.env splitOp.kind = releaseOp.startAt.toNs program.env := by
  decide +kernel

theorem fresh_split_record : Protocol.recordKeys program.env splitOp.writes = [(.c, 2)] ∧
    (2 ∉ List.range (protocol.merged.mout.hi.eval program.env)) := by decide +kernel

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 14300 := by
  decide +kernel

theorem parameter_scope : ParameterScope.checkFile program.params program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem allocation_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  decide +kernel

theorem record_ssa :
    (raw.flatMap (fun op ↦ Protocol.recordKeys program.env op.writes)).Nodup := by
  decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

theorem source_spine : source.body.spine = protocol.instructions :=
  TranslationValidation.read_sound source.body protocol (by decide +kernel)

theorem mandatory_decoder_work :
    ProgramResourceBounds.work timing program.env factories .decoders ops = 10000 := by
  decide +kernel

/-- Independently admitted schedules of these same instructions have mandatory decoder work.
This lower bound does not assume the compiler's start times or its chosen decoder order. -/
theorem every_schedule_lower_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 2 ≤ candidate.ledger.peak ∧ 10000 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor ops candidate same
    .decoders finish ends
  rw [mandatory_decoder_work] at bound
  change 10000 ≤ 1 * finish at bound
  omega

theorem lower_bound_has_witness : ProgramResourceBounds.SameInstructions ops region.ops :=
  List.Perm.refl _

#verify_clean source_spine
#verify_clean mandatory_decoder_work
#verify_clean every_schedule_lower_bounds
#verify_clean lower_bound_has_witness

#verify_clean source_text
#verify_clean source_protocol
#verify_clean split_binding
#verify_clean exact_carrier
#verify_clean release_after_split
#verify_clean fresh_split_record
#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
#verify_clean parameter_scope
#verify_clean allocation_ssa
#verify_clean record_ssa
#verify_clean every_service
end FormalRV.Examples.SplitBinding.split_serial_decoder

