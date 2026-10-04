import FormalRV.Compile.System.Physical.DirectFrame
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace FormalRV.Examples.DirectFrames.negative_x
sys_certify_scheduled_resources from "FormalRV/Examples/DirectFrames/negative_x.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/DirectFrames/negative_x.qec"
artifact_qec_def source := ArtifactRead.target sourceText
theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)
def code := source.codes[0]'(by decide +kernel)
def localSource := (source.gadgets[0]'(by decide +kernel)).gbody

theorem source_invocations : source.body.spine =
    [.call "flip" [.lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0,
      .var "LogicData", .var "LogicalAncilla"],
     .call "flip" [.lit 1, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0,
      .var "LogicData", .var "LogicalAncilla"]] := by decide +kernel

def env0 := Materialize.envOf [("q", 0)]
def env1 := Materialize.envOf [("q", 1)]
def first := (DirectFrame.certify code env0 localSource [raw[0]'(by decide +kernel)]).get
  (by decide +kernel)
def second := (DirectFrame.certify code env1 localSource [raw[1]'(by decide +kernel)]).get
  (by decide +kernel)

theorem first_correct (state : AddressedPauliMatrix.Density code.n) :
    DirectFrame.action code.n first.actual state = DirectFrame.action code.n first.expected state :=
  first.correct state
theorem second_correct (state : AddressedPauliMatrix.Density code.n) :
    DirectFrame.action code.n second.actual state =
      DirectFrame.action code.n second.expected state :=
  second.correct state

theorem hand_observation :
    TextResourceAudit.ScheduledMatches certificate 14 75 := by
  decide +kernel

theorem every_schedule_lower_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 14 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 14 ≤ candidate.ledger.peak ∧ 75 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have lower := ProgramResourceBounds.every_schedule_operation_floor same finish ends
    (raw[0]'(by decide +kernel)) (List.getElem_mem (by decide +kernel))
  change 75 ≤ finish at lower
  exact lower

theorem ssa_checked : WholeTraceSSA.check program.env raw = true := by cbv
theorem allocation_ssa : (WholeTraceSSA.allocations program.env raw).Nodup :=
  WholeTraceSSA.all_allocations_unique ssa_checked
theorem record_ssa : (ProtocolSSA.writes program.env raw).Nodup :=
  WholeTraceSSA.all_records_unique ssa_checked

theorem parameter_scope : ParameterScope.checkFile program.params program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean first_correct
#verify_clean source_surface
#verify_clean source_invocations
#verify_clean second_correct
#verify_clean hand_observation
#verify_clean every_schedule_lower_bounds
#verify_clean allocation_ssa
#verify_clean record_ssa
#verify_clean parameter_scope
#verify_clean every_service
end FormalRV.Examples.DirectFrames.negative_x
