import FormalRV.Compile.Injection.Canonical.CanonicalRotation
import FormalRV.Compile.FileCertificate.DynamicFileQuantum

/-!
# Certified QEC rotation file versus the exact source unitary

This module proves `correct`: a common quantum certificate connects the actual QEC rotation file to the exact
source unitary, including arbitrary encoded inputs and the entire unchanged classical record store. `outputs`
and `observed` give the certified outputs and their observation.
-/

namespace FormalRV.Compile.CertifiedRotationInstrument

open FormalRV.QParamPPM Instrument CanonicalSourceExecution
open AddressedPauliMatrix TranslationValidation

variable {sourceFile : FormalRV.QParamQEC.Syntax.SourceFile} {target :
  FormalRV.QParamQEC.Syntax.File}
  {environment : Environment} {width dataCapacity sourceWidth : Nat}
  {place : Placement} {inventory : List GroundFactor} {loopBudget callFuel syntaxBudget : Nat}
  (certificate : DynamicFileQuantum.Certificate sourceFile target environment width dataCapacity
    sourceWidth place inventory loopBudget callFuel syntaxBudget)

noncomputable def outputs (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :=
  certificate.structural.replay.plan.run (CursorFileExecution.leaf certificate.structural)
    ⟨DynamicFileStructure.initialCursor environment,
      ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩

noncomputable def observed (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :=
  (outputs certificate outcomes ρ).map (CursorFileExecution.observation
    (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) certificate.structural initial)

theorem correct (negative : Bool) (factors : List PFactorS)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
    (words : List Word)
    (capsule : sourceFile.progBody =
      some (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
    (resolved : sourceWords dataCapacity sourceWidth (CheckedExecution.sourceContext environment)
      factors = some words)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural) target.gadgets
      syntaxBudget callFuel (CheckedExecution.targetContext environment) target.body
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩ =
      .ok ((outputs certificate outcomes ρ).map GuardedObservation.State.physical) ∧
    observed certificate initial outcomes ρ =
      [⟨let U := FormalRV.PauliRotation.rotOf
          (RotationPrimitive.angle negative
            ((CheckedExecution.sourceContext environment).index exponent))
          (product sourceWidth words)
        U * EncodingIsometry.encodeDensity certificate.sourceEncoder ρ * U.conjTranspose,
        initial⟩] := by
  refine ⟨(certificate.correct initial outcomes ρ).1, ?_⟩
  have execution := (certificate.correct initial outcomes ρ).2.1
  rw [capsule, Option.getD_some, CanonicalRotation.correct dataCapacity sourceWidth
    sourceFile.gadgets callFuel (CheckedExecution.sourceContext environment) negative factors
    exponent magic ancLo ancHi bitLo bitHi words resolved] at execution
  exact (Except.ok.inj execution).symm

#verify_clean correct

end FormalRV.Compile.CertifiedRotationInstrument
