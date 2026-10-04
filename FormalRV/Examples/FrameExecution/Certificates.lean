import FormalRV.Compile.System.Physical.SystemFrameExecution
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual OCaml QEC-to-system exports, complete successful quantum executions, and separate
machine resource certificates. The local frame proofs use the declared source code rows. -/
namespace FormalRV.Examples.FrameExecution
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace steane_x
sys_certify_scheduled_resources from "FormalRV/Examples/FrameExecution/steane_x.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/FrameExecution/steane_x.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def receipt := (DirectFrame.certify code program.env source.body raw).get (by decide +kernel)

noncomputable def fallback : Leaf (AddressedPauliMatrix.Density code.n) :=
  SystemPhysicalInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 5)

/-- Full output state, including unchanged classical records; success is proved explicitly. -/
theorem full_execution (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) [] [] 0 program.env 0
      program.body state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] :=
  SystemFrameExecution.receipt_program receipt fallback 0 [] [] 0 program.body
    (by decide +kernel) state

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 7 50 :=
  by decide +kernel

theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 7 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 7 ≤ candidate.ledger.peak ∧ 50 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_operation_floor same finish ends
    (raw[0]'(by decide +kernel)) (List.getElem_mem (by decide +kernel))
  change 50 ≤ finish at bound
  exact bound

#verify_clean source_surface
#verify_clean full_execution
#verify_clean hand_resources
#verify_clean every_schedule_bounds
end steane_x

namespace steane_y
sys_certify_scheduled_resources from "FormalRV/Examples/FrameExecution/steane_y.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/FrameExecution/steane_y.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def receipt := (DirectFrame.certify code program.env source.body raw).get (by decide +kernel)

noncomputable def fallback : Leaf (AddressedPauliMatrix.Density code.n) :=
  SystemPhysicalInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 5)

/-- Full output state, including unchanged classical records; success is proved explicitly. -/
theorem full_execution (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) [] [] 0 program.env 0
      program.body state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] :=
  SystemFrameExecution.receipt_program receipt fallback 0 [] [] 0 program.body
    (by decide +kernel) state

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 7 125 :=
  by decide +kernel

theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 7 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 7 ≤ candidate.ledger.peak ∧ 125 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_operation_floor same finish ends
    (raw[0]'(by decide +kernel)) (List.getElem_mem (by decide +kernel))
  change 125 ≤ finish at bound
  exact bound

#verify_clean source_surface
#verify_clean full_execution
#verify_clean hand_resources
#verify_clean every_schedule_bounds
end steane_y

namespace five_y
sys_certify_scheduled_resources from "FormalRV/Examples/FrameExecution/five_y.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/FrameExecution/five_y.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def receipt := (DirectFrame.certify code program.env source.body raw).get (by decide +kernel)

noncomputable def fallback : Leaf (AddressedPauliMatrix.Density code.n) :=
  SystemPhysicalInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 3)

/-- Full output state, including unchanged classical records; success is proved explicitly. -/
theorem full_execution (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) [] [] 0 program.env 0
      program.body state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] :=
  SystemFrameExecution.receipt_program receipt fallback 0 [] [] 0 program.body
    (by decide +kernel) state

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 5 80 :=
  by decide +kernel

theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 5 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 5 ≤ candidate.ledger.peak ∧ 80 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_operation_floor same finish ends
    (raw[0]'(by decide +kernel)) (List.getElem_mem (by decide +kernel))
  change 80 ≤ finish at bound
  exact bound

#verify_clean source_surface
#verify_clean full_execution
#verify_clean hand_resources
#verify_clean every_schedule_bounds
end five_y

namespace negative_x
sys_certify_scheduled_resources from "FormalRV/Examples/FrameExecution/negative_x.sysprog"
artifact_text_def sourceText from "FormalRV/Examples/FrameExecution/negative_x.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)
def receipt := (DirectFrame.certify code program.env source.body raw).get (by decide +kernel)

noncomputable def fallback : Leaf (AddressedPauliMatrix.Density code.n) :=
  SystemPhysicalInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 5)

/-- Full output state, including unchanged classical records; success is proved explicitly. -/
theorem full_execution (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (SystemFrameExecution.leaf code.n 0 fallback) [] [] 0 program.env 0
      program.body state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] :=
  SystemFrameExecution.receipt_program receipt fallback 0 [] [] 0 program.body
    (by decide +kernel) state

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 7 75 :=
  by decide +kernel

theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 7 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 7 ≤ candidate.ledger.peak ∧ 75 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_operation_floor same finish ends
    (raw[0]'(by decide +kernel)) (List.getElem_mem (by decide +kernel))
  change 75 ≤ finish at bound
  exact bound

#verify_clean source_surface
#verify_clean full_execution
#verify_clean hand_resources
#verify_clean every_schedule_bounds
end negative_x

end FormalRV.Examples.FrameExecution
