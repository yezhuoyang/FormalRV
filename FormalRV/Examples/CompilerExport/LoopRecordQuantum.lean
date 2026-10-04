import FormalRV.Examples.CompilerExport.LoopRecordOrder
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Whole-file quantum checks for the loop-order counterexample and its one-selector repair.
The rejected file decodes successfully; the failure is correspondence with the source record's
latest producer. The physical declaration is the actual one-qubit code exported by OCaml. -/
namespace FormalRV.CompilerExportTests.LoopRecordQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open LoopRecordOrder
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def inventory : List GroundFactor := [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z)]
def place : Placement := fun address offset ↦ address.2 + offset

theorem old_syntax_decodes :
    (GuardedTargetExecution.expand LoopRecordOrderSnapshot.target.gadgets 128 8
      (CheckedExecution.targetContext {}) LoopRecordOrderSnapshot.target.body.spine).isOk =
      true := by decide +kernel

theorem old_quantum_refused :
    (DynamicFileQuantum.certify LoopRecordOrderSnapshot.source LoopRecordOrderSnapshot.target
      {} rfl 2 2 2 place inventory 128 8 128).isOk = false := by decide +kernel

def produced := DynamicFileQuantum.certify LoopRecordOrderSnapshot.source corrected
  {} rfl 2 2 2 place inventory 128 8 128

theorem repaired_quantum_accepted : produced.toOption.isSome = true := by decide +kernel

theorem current_compiler_quantum_accepted :
    (DynamicFileQuantum.certify LoopRecordOrderFixture.source LoopRecordOrderFixture.target
      {} rfl 2 2 2 place inventory 128 8 128).isOk = true := by decide +kernel

def certificate := produced.toOption.get repaired_quantum_accepted

theorem correct (budget fuel : Nat) (hb : 128 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 2) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      corrected.gadgets budget fuel (CheckedExecution.targetContext {}) corrected.body
        start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 2 2)
      LoopRecordOrderSnapshot.source.gadgets fuel
      (CheckedExecution.sourceContext {}) (LoopRecordOrderSnapshot.source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 2)
          (sourceWidth := 2) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean old_syntax_decodes
#verify_clean old_quantum_refused
#verify_clean repaired_quantum_accepted
#verify_clean current_compiler_quantum_accepted
#verify_clean certificate
#verify_clean correct

end FormalRV.CompilerExportTests.LoopRecordQuantum
