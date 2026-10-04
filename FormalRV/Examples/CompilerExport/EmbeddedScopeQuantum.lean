import FormalRV.Examples.CompilerExport.EmbeddedScope
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Independent quantum certificates for the actual and constructed nested embedding outputs. -/
namespace FormalRV.CompilerExportTests.EmbeddedScopeQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix EmbeddedScope EmbeddedScopeFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦
  if address.1 = "LogicData" then address.2 else 4 + address.2

def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z), ("LogicData", 2, 0, .z),
    ("LogicData", 3, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def actual := DynamicFileQuantum.certify source target (environment 2) rfl
  6 4 6 place inventory 64 8 64
theorem actual_accepted : actual.toOption.isSome = true := by decide +kernel
def certificate := actual.toOption.get actual_accepted

theorem generated_accepted :
    (DynamicFileQuantum.certify source generated (environment 2) rfl
      6 4 6 place inventory 64 8 64).isOk = true := by decide +kernel

def eraseEmbeddings : QParamPPMAST → QParamPPMAST
  | .embed _ inside => eraseEmbeddings inside
  | .app first second => .app (eraseEmbeddings first) (eraseEmbeddings second)
  | .cond site inside => .cond site (eraseEmbeddings inside)
  | program => program

theorem missing_offsets_refused :
    (DynamicFileQuantum.certify
      { source with progBody := some (eraseEmbeddings body) } target (environment 2) rfl
      6 4 6 place inventory 64 8 64).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 64 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 6) :=
      ⟨DynamicFileStructure.initialCursor (environment 2),
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext (environment 2))
        target.body start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 4 6) source.gadgets fuel
      (CheckedExecution.sourceContext (environment 2)) body
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 4)
          (sourceWidth := 6) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean actual_accepted
#verify_clean generated_accepted
#verify_clean missing_offsets_refused
#verify_clean correct

end FormalRV.CompilerExportTests.EmbeddedScopeQuantum
