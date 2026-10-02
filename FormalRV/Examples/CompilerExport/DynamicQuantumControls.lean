import FormalRV.Examples.CompilerExport.DynamicGuardedArtifact
import FormalRV.Examples.CompilerExport.ArtifactFixtures

/-! Common-producer regressions for a declared data input, a skipped preparation followed by
an unconditional delivery, and a nested retained-guard mutation. -/
namespace FormalRV.CompilerArtifactTests.DynamicQuantumControls

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦
  if address.1 = "LogicData" then 0 else address.2 + 1

def inventory : List TranslationValidation.GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def produced := DynamicFileQuantum.certify GuardedPreparation.source GuardedPreparation.target
  {} rfl 3 1 3 place inventory 128 8 128

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem declared_input : certificate.inputWidth = 1 := by decide +kernel

theorem source_execution (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 3) GuardedPreparation.source.gadgets 8
      (CheckedExecution.sourceContext {}) (GuardedPreparation.source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
      .ok ((certificate.structural.replay.plan.run (CursorFileExecution.leaf certificate.structural)
        ⟨DynamicFileStructure.initialCursor {},
          ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩).map
            (CursorFileExecution.observation (dataCapacity := 1) (sourceWidth := 3)
              certificate.structural initial)) :=
  (certificate.correct initial outcomes ρ).2.1

def nestSource : QParamPPMAST → QParamPPMAST
  | .app first second => .app (nestSource first) (nestSource second)
  | .cond record body => .cond record (.cond record body)
  | other => other

def nestTarget : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .seq first second => .seq (nestTarget first) (nestTarget second)
  | .guard selectors body => .guard selectors (.guard selectors body)
  | other => other

def nestedSource := { Parsed.GuardedOverwrite.source with
  progBody := Parsed.GuardedOverwrite.source.progBody.map nestSource }

def nestedTarget := { Parsed.GuardedOverwrite.target with
  body := nestTarget Parsed.GuardedOverwrite.target.body }

def nestedProduced := DynamicFileQuantum.certify nestedSource nestedTarget {} rfl 2 0 1
  DynamicGuardedArtifact.place DynamicGuardedArtifact.inventory 128 8 128

theorem nested_accepted : nestedProduced.toOption.isSome = true := by decide +kernel

def nestedCertificate := nestedProduced.toOption.get nested_accepted

theorem nested_source_execution (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density nestedCertificate.inputWidth) :
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) nestedSource.gadgets 8
      (CheckedExecution.sourceContext {}) (nestedSource.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity nestedCertificate.sourceEncoder ρ, initial⟩ =
      .ok ((nestedCertificate.structural.replay.plan.run
        (CursorFileExecution.leaf nestedCertificate.structural)
        ⟨DynamicFileStructure.initialCursor {},
          ⟨EncodingIsometry.encodeDensity nestedCertificate.encoder ρ, outcomes⟩⟩).map
            (CursorFileExecution.observation (dataCapacity := 0) (sourceWidth := 1)
              nestedCertificate.structural initial)) :=
  (nestedCertificate.correct initial outcomes ρ).2.1

theorem missing_inner_guard_refused :
    (DynamicFileQuantum.certify nestedSource Parsed.GuardedOverwrite.target {} rfl 2 0 1
      DynamicGuardedArtifact.place DynamicGuardedArtifact.inventory 128 8 128).isOk = false := by
  decide +kernel

#verify_clean accepted
#verify_clean declared_input
#verify_clean source_execution
#verify_clean nested_accepted
#verify_clean nested_source_execution
#verify_clean missing_inner_guard_refused

end FormalRV.CompilerArtifactTests.DynamicQuantumControls
