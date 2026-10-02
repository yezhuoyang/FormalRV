import FormalRV.Examples.SourceNormalization.Shadowed
import FormalRV.Examples.SourceNormalization.Nested

/-! Actual native exports for formal/loop shadowing and all three source loop constructors.
Mutations target instruction coverage, trip counts, ambient capacity and variable capture. -/
namespace FormalRV.Examples.SourceNormalization.Audit
open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem previous_gate_refused : SourceFormalRenaming.checkFile
    Shadowed.source Shadowed.normalizedSource = false := by decide +kernel

private def changedProgram (change : QParamPPMAST → QParamPPMAST) : SourceFile :=
  { Shadowed.normalizedSource with progBody := Shadowed.normalizedSource.progBody.map change }

def wrongBound : SourceFile := changedProgram fun p ↦ match p with
  | .forRange v lo _ b => .forRange v lo (.lit 0) b
  | p => p

def droppedCall : SourceFile := changedProgram fun p ↦ match p with
  | .forRange v lo hi _ => .forRange v lo hi .nop
  | p => p

def wrongArgument : SourceFile := changedProgram fun p ↦ match p with
  | .forRange v lo hi (.call name _ placement) =>
      .forRange v lo hi (.call name [.lit 1] placement)
  | p => p

def capturedGlobal : SourceFile := changedProgram fun p ↦ match p with
  | .forRange v lo hi b =>
      .forRange "qecLoop0" lo hi (b.substE [(v, .var "qecLoop0")])
  | p => p

def wrongCapacity : SourceFile := { Shadowed.normalizedSource with progQubits := some (.lit 1) }

def wrongDirection : SourceFile :=
  { Nested.normalizedSource with progBody := Nested.normalizedSource.progBody.map fun p ↦
      match p with
      | .forRange v _ hi b => .forRangeDown v hi b
      | p => p }

theorem wrong_bound_refused :
    SourceNormalization.checkFile Shadowed.source wrongBound = false := by decide +kernel

theorem dropped_call_refused :
    SourceNormalization.checkFile Shadowed.source droppedCall = false := by decide +kernel

theorem wrong_argument_refused :
    SourceNormalization.checkFile Shadowed.source wrongArgument = false := by decide +kernel

theorem captured_global_refused :
    SourceNormalization.checkFile Shadowed.source capturedGlobal = false := by decide +kernel

theorem wrong_capacity_refused :
    SourceNormalization.checkFile Shadowed.source wrongCapacity = false := by decide +kernel

theorem wrong_direction_refused :
    SourceNormalization.checkFile Nested.source wrongDirection = false := by decide +kernel

#verify_clean previous_gate_refused
#verify_clean wrong_bound_refused
#verify_clean dropped_call_refused
#verify_clean wrong_argument_refused
#verify_clean captured_global_refused
#verify_clean wrong_capacity_refused
#verify_clean wrong_direction_refused
end
end FormalRV.Examples.SourceNormalization.Audit
