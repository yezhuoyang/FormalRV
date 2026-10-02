import FormalRV.Examples.CompilerExport.LocalSequence

/-! The actual OCaml output has a whole-file quantum certificate. Mutation controls reject
an omitted plus preparation and a stale final selector. This endpoint uses the real emitted
file; the uniform reference-walk theorem is separately exercised in LocalSequence. -/
namespace FormalRV.CompilerExportTests.LocalSequenceQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalSequence LocalSequenceFixture AddressedPauliMatrix
open FormalRV.QParamQEC.Syntax (Prog)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def mutate (missingPlus : Bool) : Prog → Prog
  | .seq first second => .seq (mutate missingPlus first) (mutate missingPlus second)
  | .stmt (.prepPlus band) => if missingPlus then .skip else .stmt (.prepPlus band)
  | .stmt (.condFrame selectors factors) =>
      if missingPlus then .stmt (.condFrame selectors factors)
      else .stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 0] factors)
  | other => other

theorem missing_plus_refused :
    (DynamicFileQuantum.certify source { target with body := mutate true target.body }
      (environment 0) rfl 5 1 4 place inventory 192 8 192).isOk = false := by decide +kernel

theorem stale_selector_refused :
    (DynamicFileQuantum.certify source { target with body := mutate false target.body }
      (environment 0) rfl 5 1 4 place inventory 192 8 192).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 192 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 5) :=
      ⟨DynamicFileStructure.initialCursor (environment 0),
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext (environment 0)) target.body
        start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 4) source.gadgets fuel
      (CheckedExecution.sourceContext (environment 0)) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
          (sourceWidth := 4) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean missing_plus_refused
#verify_clean stale_selector_refused
#verify_clean correct

end FormalRV.CompilerExportTests.LocalSequenceQuantum
