import FormalRV.Compile.Extraction.MaintenanceQuantum
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompiledMaintenance.Proofs

namespace FormalRV.Examples.CompiledMaintenance.Quantum
open FormalRV.Compile
open FormalRV.System.SysProg
open FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace rounds_1
open FormalRV.Examples.CompiledMaintenance.rounds_1

artifact_text_def qecText from "FormalRV/Examples/CompiledMaintenance/rounds_1.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem source_code : qecSource.codes = [sourceCode] := by decide +kernel

def chunks := (List.range 1).map maintenance
def circuit := chunks.flatten

/-- Each child round proves only its own actual instruction list. -/
theorem local_checks : List.Forall₂
    (fun ops n ↦ MaintenanceQuantum.check sourceCode 8 4 n program.env ops = true)
    chunks (List.replicate 1 1) := by decide +kernel

theorem composed_check : MaintenanceQuantum.check sourceCode 8 4 1
    program.env circuit = true := by
  have joined := MaintenanceQuantum.check_chunks sourceCode 8 4 program.env
    source_valid (by decide +kernel) chunks (List.replicate 1 1) local_checks
  simpa only [List.sum_replicate, Nat.mul_one] using joined

/-- The source-requested checks, added maintenance and two decoders cover the entire output. -/
theorem complete_partition : raw = raw.take 17 ++ circuit ++ raw.drop 34 ∧
    (raw.drop 34).length = 2 ∧
    (raw.drop 34).all (fun op ↦ match op.kind with
      | .decodeSyndrome _ => true | _ => false) = true := by decide +kernel

/-- Arbitrary mixed eight-qubit input: the other block need not be separable. -/
theorem preserves (ρ : SystemSurgeryQuantum.Density 8)
    (hρ : MaintenanceQuantum.InCode sourceCode 8 4 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 2) :
    MaintenanceQuantum.run 8 2 program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenanceQuantum.checked_preserves sourceCode 8 4 1 program.env circuit
    composed_check outcomes arity ρ hρ

/-- The same full program satisfies every service capacity at every scheduled instant. -/
theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean every_service
#verify_clean source_text
#verify_clean source_code
#verify_clean local_checks
#verify_clean composed_check
#verify_clean complete_partition
#verify_clean preserves
end rounds_1

namespace rounds_3
open FormalRV.Examples.CompiledMaintenance.rounds_3

artifact_text_def qecText from "FormalRV/Examples/CompiledMaintenance/rounds_3.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem source_code : qecSource.codes = [sourceCode] := by decide +kernel

def chunks := (List.range 3).map maintenance
def circuit := chunks.flatten

/-- Each child round proves only its own actual instruction list. -/
theorem local_checks : List.Forall₂
    (fun ops n ↦ MaintenanceQuantum.check sourceCode 8 4 n program.env ops = true)
    chunks (List.replicate 3 1) := by decide +kernel

theorem composed_check : MaintenanceQuantum.check sourceCode 8 4 3
    program.env circuit = true := by
  have joined := MaintenanceQuantum.check_chunks sourceCode 8 4 program.env
    source_valid (by decide +kernel) chunks (List.replicate 3 1) local_checks
  simpa only [List.sum_replicate, Nat.mul_one] using joined

/-- The source-requested checks, added maintenance and two decoders cover the entire output. -/
theorem complete_partition : raw = raw.take 51 ++ circuit ++ raw.drop 102 ∧
    (raw.drop 102).length = 2 ∧
    (raw.drop 102).all (fun op ↦ match op.kind with
      | .decodeSyndrome _ => true | _ => false) = true := by decide +kernel

/-- Arbitrary mixed eight-qubit input: the other block need not be separable. -/
theorem preserves (ρ : SystemSurgeryQuantum.Density 8)
    (hρ : MaintenanceQuantum.InCode sourceCode 8 4 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 6) :
    MaintenanceQuantum.run 8 6 program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenanceQuantum.checked_preserves sourceCode 8 4 3 program.env circuit
    composed_check outcomes arity ρ hρ

/-- The same full program satisfies every service capacity at every scheduled instant. -/
theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean every_service
#verify_clean source_text
#verify_clean source_code
#verify_clean local_checks
#verify_clean composed_check
#verify_clean complete_partition
#verify_clean preserves
end rounds_3

namespace rounds_5
open FormalRV.Examples.CompiledMaintenance.rounds_5

artifact_text_def qecText from "FormalRV/Examples/CompiledMaintenance/rounds_5.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem source_code : qecSource.codes = [sourceCode] := by decide +kernel

def chunks := (List.range 5).map maintenance
def circuit := chunks.flatten

/-- Each child round proves only its own actual instruction list. -/
theorem local_checks : List.Forall₂
    (fun ops n ↦ MaintenanceQuantum.check sourceCode 8 4 n program.env ops = true)
    chunks (List.replicate 5 1) := by decide +kernel

theorem composed_check : MaintenanceQuantum.check sourceCode 8 4 5
    program.env circuit = true := by
  have joined := MaintenanceQuantum.check_chunks sourceCode 8 4 program.env
    source_valid (by decide +kernel) chunks (List.replicate 5 1) local_checks
  simpa only [List.sum_replicate, Nat.mul_one] using joined

/-- The source-requested checks, added maintenance and two decoders cover the entire output. -/
theorem complete_partition : raw = raw.take 85 ++ circuit ++ raw.drop 170 ∧
    (raw.drop 170).length = 2 ∧
    (raw.drop 170).all (fun op ↦ match op.kind with
      | .decodeSyndrome _ => true | _ => false) = true := by decide +kernel

/-- Arbitrary mixed eight-qubit input: the other block need not be separable. -/
theorem preserves (ρ : SystemSurgeryQuantum.Density 8)
    (hρ : MaintenanceQuantum.InCode sourceCode 8 4 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 10) :
    MaintenanceQuantum.run 8 10 program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenanceQuantum.checked_preserves sourceCode 8 4 5 program.env circuit
    composed_check outcomes arity ρ hρ

/-- The same full program satisfies every service capacity at every scheduled instant. -/
theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean every_service
#verify_clean source_text
#verify_clean source_code
#verify_clean local_checks
#verify_clean composed_check
#verify_clean complete_partition
#verify_clean preserves
end rounds_5

namespace Controls
open FormalRV.Examples.CompiledMaintenance.rounds_1

theorem wrong_block : MaintenanceQuantum.check sourceCode 8 0 1 program.env
    (maintenance 0) = false := by decide +kernel

theorem truncated_register : MaintenanceQuantum.check sourceCode 7 4 1 program.env
    (maintenance 0) = false := by decide +kernel

theorem changed_measurement : MaintenanceQuantum.check sourceCode 8 4 1 program.env
    ((maintenance 0).map FormalRV.Examples.CompiledMaintenance.Controls.wrongBasis) = false := by
  decide +kernel

theorem missing_reset : MaintenanceQuantum.check sourceCode 8 4 1 program.env
    ((maintenance 0).drop 1) = false := by decide +kernel

theorem wrong_round_count : MaintenanceQuantum.check sourceCode 8 4 2 program.env
    (maintenance 0) = false := by decide +kernel

theorem missing_outcome (ρ : SystemSurgeryQuantum.Density 8) :
    MaintenanceQuantum.run 8 2 program.env (maintenance 0) [] ρ = none := by
  rfl

#verify_clean wrong_block
#verify_clean truncated_register
#verify_clean changed_measurement
#verify_clean missing_reset
#verify_clean wrong_round_count
#verify_clean missing_outcome
end Controls
end FormalRV.Examples.CompiledMaintenance.Quantum
