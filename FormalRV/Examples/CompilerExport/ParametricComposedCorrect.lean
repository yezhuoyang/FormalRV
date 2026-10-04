import FormalRV.Examples.CompilerExport.ParametricCallQuantum
import FormalRV.Examples.CompilerExport.ParametricNestedQuantum
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Exact execution endpoints for the actual call-loop and nested-loop compiler artifacts.
Each theorem retains arbitrary input operators, records, outcomes and sufficient budgets. -/

namespace FormalRV.CompilerExportTests.ParametricCallComposition

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open ParametricRotationCertificate (place inventory environment)

private def acceptedValue {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : α := by
  cases result with
  | ok value => exact value
  | error message => simp [Except.isOk, Except.toBool] at accepted

def certificate (count exponent : Nat) :
    DynamicFileQuantum.Certificate source target (environment count exponent)
      9 1 1 place inventory 256 8 256 :=
  acceptedValue (DynamicFileQuantum.certify source target (environment count exponent)
    rfl 9 1 1 place inventory 256 8 256) (generated count exponent)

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

#verify_clean certificate
#verify_clean correct

end FormalRV.CompilerExportTests.ParametricCallComposition

namespace FormalRV.CompilerExportTests.ParametricNestedComposition

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open ParametricRotationCertificate (place inventory)

private def acceptedValue {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : α := by
  cases result with
  | ok value => exact value
  | error message => simp [Except.isOk, Except.toBool] at accepted

def certificate (count columns exponent : Nat) :
    DynamicFileQuantum.Certificate source target (environment count columns exponent)
      9 1 1 place inventory 256 8 256 :=
  acceptedValue (DynamicFileQuantum.certify source target (environment count columns exponent)
    rfl 9 1 1 place inventory 256 8 256) (generated count columns exponent)

theorem correct (count columns exponent budget fuel : Nat) (hb : 256 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate count columns exponent).inputWidth) :
    let c := certificate count columns exponent
    let start : GuardedObservation.State (Density 9) :=
      ⟨DynamicFileStructure.initialCursor (environment count columns exponent),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext (environment count columns exponent)) target.body
      start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 1) source.gadgets fuel
      (CheckedExecution.sourceContext (environment count columns exponent))
      (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
        (sourceWidth := 1) c.structural initial)) :=
  CertifiedFuel.correct (certificate count columns exponent) budget fuel hb hf initial outcomes ρ

#verify_clean certificate
#verify_clean correct

end FormalRV.CompilerExportTests.ParametricNestedComposition
