import FormalRV.Compile.System.Protocol.SystemDeliveryPorts
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.DeliveryPorts.Source
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-!
# Magic-state delivery ports in compiled T and CCZ requests

This module certifies the scheduled resources of the compiled delivery examples in `FormalRV/Examples/DeliveryPorts/`
(`t_serial`, `t_parallel`, `t_slow_prepare`, `t_slow_factory` and `ccz_serial` `.sysprog` files) and checks the
emitted ports against the compiler inputs `tSource` and `cczSource`: the `.qec` texts match the sources
(`t_source_text`, `ccz_source_text`), each delivery uses the typed port for its species (`typed_ports`,
`machine_variants_preserve_ports`), the allocation covers exactly the code-sized batch (`actual_allocation_ports`),
and the programs contain only preparation instructions (`complete_instruction_coverage`). It also proves that every
output lies in the source allocation (`output_ownership`), that paired outputs are disjoint (`output_separation`),
and that factory workspaces are returned after each delivery (`t_factory_workspaces_returned`,
`ccz_factory_workspaces_returned`).
-/

namespace FormalRV.Examples.DeliveryPorts
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (MagicKind)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace TSerial
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/t_serial.sysprog"
end TSerial
namespace TParallel
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/t_parallel.sysprog"
end TParallel
namespace TSlowPrepare
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/t_slow_prepare.sysprog"
end TSlowPrepare
namespace TSlowFactory
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/t_slow_factory.sysprog"
end TSlowFactory
namespace CCZSerial
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/ccz_serial.sysprog"
end CCZSerial

artifact_text_def tText from "FormalRV/Examples/DeliveryPorts/t_serial.qec"
artifact_text_def cczText from "FormalRV/Examples/DeliveryPorts/ccz_serial.qec"

abbrev code := tSource.codes.get ⟨0, by decide⟩

theorem code_from_source : tSource.codes = [code] ∧ cczSource.codes = [code] ∧
    code.n = 7 ∧ code.k = 1 ∧ CodeInterpretation.checkCode code = true := by decide +kernel

theorem t_source_text : ArtifactSurface.significantLines tText =
    (ArtifactSurface.targetLines tSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound tText tSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta tText
    rw [String.toList_ofList]
    decide +kernel)

theorem ccz_source_text : ArtifactSurface.significantLines cczText =
    (ArtifactSurface.targetLines cczSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound cczText cczSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta cczText
    rw [String.toList_ofList]
    decide +kernel)

theorem source_preparation_pairs : tSource.body.spine =
    SystemMagicPreparation.sourcePair .tState (.lit 2) ⟨.lit 0, .lit 2⟩ ∧
    cczSource.body.spine =
      SystemMagicPreparation.sourcePair .cczState (.lit 2) ⟨.lit 0, .lit 6⟩ := by decide +kernel

def deliveries (ops : List SysOp) : List SysOp :=
  ops.filter (fun op ↦ match op.kind with | .requestMagic _ => true | _ => false)

def actualPorts (ops : List SysOp) : List (List (Reg × Nat)) :=
  (deliveries ops).map (fun op ↦ Lifetimes.keysOf (fun _ ↦ 0) 1 op.qubits)

def expectedPorts (species : MagicKind) : List (List (Reg × Nat)) :=
  (List.range 2).map (fun i ↦ siteKeysAt (fun _ ↦ 0) 1
    (SystemDeliveryPorts.port code species (.lit 0) (.lit i)))

theorem typed_ports : actualPorts TSerial.ops = expectedPorts .tState ∧
    actualPorts CCZSerial.ops = expectedPorts .cczState ∧
    (deliveries TSerial.ops).map SysOp.kind = List.replicate 2 (.requestMagic 0) ∧
    (deliveries CCZSerial.ops).map SysOp.kind = List.replicate 2 (.requestMagic 1) := by
  decide +kernel

def allocatedPorts (ops : List SysOp) : List (List (Reg × Nat)) :=
  (ops.filter (fun op ↦ match op.kind with | .requestAncilla _ => true | _ => false)).map
    (Lifetimes.allocationKeys (fun _ ↦ 0))

/-- The emitted allocation covers exactly the code-sized batch, with no extra output blocks. -/
theorem actual_allocation_ports : allocatedPorts TSerial.ops =
    [siteKeysAt (fun _ ↦ 0) 1 (SystemDeliveryPorts.allocation code .tState (.lit 0) (.lit 2))] ∧
    allocatedPorts CCZSerial.ops =
    [siteKeysAt (fun _ ↦ 0) 1
      (SystemDeliveryPorts.allocation code .cczState (.lit 0) (.lit 2))] := by
  decide +kernel

def onlyPreparation (ops : List SysOp) : Bool := ops.all (fun op ↦ match op.kind with
  | .requestAncilla _ | .requestMagic _ | .releaseAncilla _ => true
  | _ => false)

/-- No unexamined quantum gate, measurement, or classical side-effect instruction is hidden. -/
theorem complete_instruction_coverage : onlyPreparation TSerial.ops = true ∧
    onlyPreparation CCZSerial.ops = true := by decide +kernel

theorem machine_variants_preserve_ports : actualPorts TParallel.ops = expectedPorts .tState ∧
    actualPorts TSlowPrepare.ops = expectedPorts .tState ∧
    actualPorts TSlowFactory.ops = expectedPorts .tState := by decide +kernel

/-- Every output belongs to the source allocation, by the general batch rule. -/
theorem output_ownership (species : MagicKind) (index : Nat) (inside : index < 2) :
    siteKeysAt (fun _ ↦ 0) 1 (SystemDeliveryPorts.port code species (.lit 0) (.lit index)) ⊆
      siteKeysAt (fun _ ↦ 0) 1 (SystemDeliveryPorts.allocation code species (.lit 0) (.lit 2)) :=
  SystemDeliveryPorts.port_contained code species (.lit 0) (.lit 2) (.lit index) _ inside

/-- The actual paired outputs are disjoint, including all 21 qubits in each CCZ output. -/
theorem output_separation (species : MagicKind) :
    List.Disjoint
      (siteKeysAt (fun _ ↦ 0) 1 (SystemDeliveryPorts.port code species (.lit 0) (.lit 0)))
      (siteKeysAt (fun _ ↦ 0) 1 (SystemDeliveryPorts.port code species (.lit 0) (.lit 1))) :=
  SystemDeliveryPorts.ports_disjoint code species (.lit 0) (.lit 0) (.lit 1) _ (by decide)

def workspaceReturned (env : String → Nat) (timing : SysParams) (ops : List SysOp) : Prop :=
  ∀ delivery ∈ deliveries ops, ∃ release ∈ ops,
    Lifetimes.releasedKeys env release = Lifetimes.workspaceKeys env delivery ∧
    delivery.startAt.toNs env + opHoldNsAt timing env delivery.kind ≤ release.startAt.toNs env

theorem t_factory_workspaces_returned :
    workspaceReturned TSerial.program.env TSerial.timing TSerial.ops := by
  unfold workspaceReturned deliveries
  decide +kernel

theorem ccz_factory_workspaces_returned :
    workspaceReturned CCZSerial.program.env CCZSerial.timing CCZSerial.ops := by
  unfold workspaceReturned deliveries
  decide +kernel

theorem exact_resources :
    TextResourceAudit.ScheduledMatches TSerial.certificate 16 2000 ∧
    TextResourceAudit.ScheduledMatches TParallel.certificate 18 1500 ∧
    TextResourceAudit.ScheduledMatches TSlowPrepare.certificate 16 3000 ∧
    TextResourceAudit.ScheduledMatches TSlowFactory.certificate 16 3000 ∧
    TextResourceAudit.ScheduledMatches CCZSerial.certificate 44 2000 := by decide +kernel

#verify_clean code_from_source
#verify_clean t_source_text
#verify_clean ccz_source_text
#verify_clean source_preparation_pairs
#verify_clean typed_ports
#verify_clean actual_allocation_ports
#verify_clean complete_instruction_coverage
#verify_clean machine_variants_preserve_ports
#verify_clean output_ownership
#verify_clean output_separation
#verify_clean t_factory_workspaces_returned
#verify_clean ccz_factory_workspaces_returned
#verify_clean exact_resources

end FormalRV.Examples.DeliveryPorts
