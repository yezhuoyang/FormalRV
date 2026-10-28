import FormalRV.Compile.Injection.Selected.SelectedTCorrectness
import FormalRV.Compile.FileCertificate.DynamicFileQuantum

/-!
# Certified QEC injection instruments

This module proves `correct`: a complete certified QEC injection instrument gives the exact selected-data
states and records, listed by `outputs` and observed through `observed`. The receipt supplies the actual
surgery, preparation and decoding equations, and no component channel equality is assumed. Code-family and
virtual placement choices stay in the receipt.
-/

namespace FormalRV.Compile.CertifiedInjectionInstrument

open FormalRV.Framework FormalRV.QParamPPM Instrument QuarterRotEncapsulation
open ObservedPreparationExecution CanonicalSourceExecution CanonicalDataDiscard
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

variable {source : Nat} {H : Type*} [Fintype H] [DecidableEq H]
  {ports : Fin source → Fin sourceWidth}

theorem correct (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis)
    (a b d : FormalRV.Shor.Program.GateLang.GExpr) (r : RotSym)
    (resolved : sourceWords dataCapacity sourceWidth (CheckedExecution.sourceContext environment)
      r.axis =
      some (SelectedDataAction.words ports axis))
    (outsideT : ∀ i, (ports i).val ≠ dataCapacity + (CheckedExecution.sourceContext
      environment).index a)
    (outsideB : ∀ i, (ports i).val ≠ dataCapacity + (CheckedExecution.sourceContext
      environment).index b)
    (outsideC : r.neg = true → ∀ i, (ports i).val ≠ dataCapacity + (CheckedExecution.sourceContext
      environment).index d)
    (carrierT : LogicalCarrier (Fin (2 ^ sourceWidth)) .tState)
    (positive negative : LogicalCarrier (Fin (2 ^ sourceWidth)) .yState)
    (ha : CanonicalPreparation.carrier dataCapacity sourceWidth .tState
      ((CheckedExecution.sourceContext environment).index a) = some carrierT)
    (hb : CanonicalPreparation.carrier dataCapacity sourceWidth .yState
      ((CheckedExecution.sourceContext environment).index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity sourceWidth .yState ((CheckedExecution.sourceContext
        environment).index d) = some negative)
    (capsule : sourceFile.progBody = some (injectTRot a b d r))
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural) target.gadgets
      syntaxBudget callFuel (CheckedExecution.targetContext environment) target.body
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩ =
      .ok ((outputs certificate outcomes ρ).map GuardedObservation.State.physical) ∧
    (observed certificate initial outcomes ρ).map (observe data) =
      InjectionRecordInstrument.ideal r.neg (product source (SelectedDataAction.words id axis))
        (observe data ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩) := by
  refine ⟨(certificate.correct initial outcomes ρ).1, ?_⟩
  have execution := (certificate.correct initial outcomes ρ).2.1
  rw [capsule, Option.getD_some] at execution
  have result := SelectedTCorrectness.correct data injective axis hd dataCapacity
    (CheckedExecution.sourceContext environment) a b d r resolved outsideT outsideB outsideC
    carrierT positive negative ha hb hc sourceFile.gadgets callFuel
    ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩
  rw [execution] at result
  exact Except.ok.inj result

#verify_clean correct

end FormalRV.Compile.CertifiedInjectionInstrument
