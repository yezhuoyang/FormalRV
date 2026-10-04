import FormalRV.Examples.CompilerExport.CallReturnFixture
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Whole-file quantum certification of the nested-call artifact at i=0. The universal
symbolic return lemmas live in CallReturnCorrect; this finite instance also checks the
complete emitted protocol, code, placement, preparation and record composition. -/
namespace FormalRV.CompilerExportTests.CallReturnQuantum

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open CallReturnFixture
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦ if address.1 = "LogicData" then 0 else 1 + address.2
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z),
    ("LogicalAncilla", 2, 0, .z), ("LogicalAncilla", 3, 0, .z)]
def environment : Environment := { vars := [("i", 0)] }
def produced := DynamicFileQuantum.certify source target environment rfl
  5 1 4 place inventory 128 8 128

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem declared_input : certificate.inputWidth = 1 := by decide +kernel

theorem aliased_storage_refused :
    (DynamicFileQuantum.certify source target environment rfl 5 1 4 (fun _ _ ↦ 0)
      inventory 128 8 128).isOk = false := by decide +kernel

theorem missing_parameter_refused :
    (DynamicFileQuantum.certify source target {} rfl 5 1 4 place inventory 128 8 128).isOk =
      false := by decide +kernel

/-- A plausible in-bounds error: shift the older caller's selector onto the returned record.
The record band exists, but it denotes the wrong source measurement. -/
def wrongCallerRecord : FormalRV.QParamQEC.Syntax.File :=
  { target with body := (target.body.spine.modify 11 (fun _ ↦
      .stmt (.condFrame [.bits .cRec ⟨.lit 2, .lit 4⟩ 0]
        [⟨"LogicData", .lit 0, .lit 0, .x, 0⟩]))).foldr .seq .skip }

theorem wrong_caller_record_refused :
    (DynamicFileQuantum.certify source wrongCallerRecord environment rfl
      5 1 4 place inventory 128 8 128).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 5) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext environment)
        target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 4) source.gadgets fuel
      (CheckedExecution.sourceContext environment) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
          (sourceWidth := 4) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean accepted
#verify_clean certificate
#verify_clean declared_input
#verify_clean aliased_storage_refused
#verify_clean missing_parameter_refused
#verify_clean wrong_caller_record_refused
#verify_clean correct

end FormalRV.CompilerExportTests.CallReturnQuantum
