import FormalRV.Examples.CompilerExport.ConstructedGuard
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Actual OCaml output and generated retained-guard syntax both receive independent quantum
certificates. Missing or unconditionally executed guards are rejected against the same source. -/
namespace FormalRV.CompilerExportTests.ConstructedGuardQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation ConstructedGuard AddressedPauliMatrix
open FormalRV.CompilerArtifactTests.GuardedPreparation (source target)
open FormalRV.QParamQEC.Syntax (Prog)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦
  if address.1 = "LogicData" then address.2 else 1 + address.2
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def actual := DynamicFileQuantum.certify source target {} rfl 3 1 3 place inventory 32 8 32
theorem actual_accepted : actual.toOption.isSome = true := by decide +kernel
def certificate := actual.toOption.get actual_accepted

theorem generated_accepted :
    (DynamicFileQuantum.certify source { target with body := generated } {} rfl
      3 1 3 place inventory 32 8 32).isOk = true := by decide +kernel

def unguard : Prog → Prog
  | .guard _ body => body
  | .seq first second => .seq (unguard first) (unguard second)
  | other => other

theorem unguarded_refused :
    (DynamicFileQuantum.certify source { target with body := unguard target.body } {} rfl
      3 1 3 place inventory 32 8 32).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext {}) target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 3) source.gadgets fuel
      (CheckedExecution.sourceContext {}) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
          (sourceWidth := 3) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean actual_accepted
#verify_clean generated_accepted
#verify_clean unguarded_refused
#verify_clean correct

end FormalRV.CompilerExportTests.ConstructedGuardQuantum
