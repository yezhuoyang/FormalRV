import FormalRV.Examples.CompilerExport.EffectContexts
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Whole-file quantum validation for the real effect-analysis regression. The positive file
prepares a logical Y state, measures c[0], then retains c[0] and that prepared port across a
loop calling a gadget that writes only m[0]. The old recursive file is a negative control. -/
namespace FormalRV.CompilerExportTests.EffectQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open EffectLoopFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦ if address.1 = "LogicData" then 0 else 1 + address.2
def inventory : List GroundFactor := [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z)]

def produced := DynamicFileQuantum.certify source target {} rfl 2 1 2 place inventory 192 8 192

theorem accepted : produced.toOption.isSome = true := by decide +kernel

def certificate := produced.toOption.get accepted

theorem recursive_quantum_refused :
    (DynamicFileQuantum.certify RecursiveEffectSnapshot.source RecursiveEffectSnapshot.target
      {} rfl 1 1 1 (fun _ _ ↦ 0) [("LogicData", 0, 0, .z)] 192 8 192).isOk = false := by
  decide +kernel

theorem aliased_storage_refused :
    (DynamicFileQuantum.certify source target {} rfl 2 1 2 (fun _ _ ↦ 0) inventory
      192 8 192).isOk = false := by decide +kernel

theorem recursive_return_quantum_refused :
    (DynamicFileQuantum.certify RecursiveReturnEffectSnapshot.source
      RecursiveReturnEffectSnapshot.target {} rfl 1 1 1 (fun _ _ ↦ 0)
      [("LogicData", 0, 0, .z)] 192 8 192).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 192 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 2) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext {}) target.body
        start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 2) source.gadgets fuel
      (CheckedExecution.sourceContext {}) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
          (sourceWidth := 2) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean accepted
#verify_clean recursive_quantum_refused
#verify_clean aliased_storage_refused
#verify_clean recursive_return_quantum_refused
#verify_clean correct

end FormalRV.CompilerExportTests.EffectQuantum
