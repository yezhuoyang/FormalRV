import FormalRV.Examples.CompilerExport.ParametricRotationCertificate
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Exact whole-file execution for the actual exported loop, uniformly in its trip count,
symbolic exponent, input operator, record store and every sufficient interpreter budget. -/
namespace FormalRV.CompilerExportTests.ParametricRotationCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation

theorem correct (count exponent budget fuel : Nat) (hb : 256 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate count exponent).inputWidth) :
    let c := certificate count exponent
    let start : GuardedObservation.State (Density 9) :=
      ⟨DynamicFileStructure.initialCursor (environment count exponent),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext (environment count exponent)) target.body
      start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 1) source.gadgets fuel
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
        (sourceWidth := 1) c.structural initial)) :=
  CertifiedFuel.correct (certificate count exponent) budget fuel hb hf initial outcomes ρ

#verify_clean correct

end FormalRV.CompilerExportTests.ParametricRotationCertificate
