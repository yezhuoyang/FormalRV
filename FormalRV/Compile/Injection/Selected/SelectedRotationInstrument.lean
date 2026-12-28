import FormalRV.Compile.Injection.CertifiedRotationInstrument
import FormalRV.Compile.Injection.Selected.SelectedDataAction

/-!
# Exact symbolic rotations on selected data

This module proves `correct`: a symbolic rotation acts exactly on any selected data subsystem, with
entangled spectators. A successful common receipt supplies the physical QEC execution, and the
selected-data equation retains the full classical store and is uniform in all source parameter
evaluations.
-/

namespace FormalRV.Compile.SelectedRotationInstrument

open FormalRV.QParamPPM Instrument CanonicalSourceExecution
open AddressedPauliMatrix TranslationValidation CanonicalDataDiscard
open CertifiedRotationInstrument

variable {sourceFile : FormalRV.QParamQEC.Syntax.SourceFile}
  {target : FormalRV.QParamQEC.Syntax.File} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (certificate : DynamicFileQuantum.Certificate sourceFile target environment width dataCapacity
    sourceWidth place inventory loopBudget callFuel syntaxBudget)
  {source : Nat} {H : Type*} [Fintype H] [DecidableEq H]
  {ports : Fin source → Fin sourceWidth}

theorem correct (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (negative : Bool) (factors : List PFactorS)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
    (capsule : sourceFile.progBody =
      some (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
    (resolved : sourceWords dataCapacity sourceWidth (CheckedExecution.sourceContext environment)
      factors = some (SelectedDataAction.words ports axis))
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural) target.gadgets
      syntaxBudget callFuel (CheckedExecution.targetContext environment) target.body
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩ =
      .ok ((outputs certificate outcomes ρ).map GuardedObservation.State.physical) ∧
    (observed certificate initial outcomes ρ).map (observe data) =
      [⟨let U := FormalRV.PauliRotation.rotOf
          (RotationPrimitive.angle negative
            ((CheckedExecution.sourceContext environment).index exponent))
          (product source (SelectedDataAction.words id axis))
        U * quantum data (EncodingIsometry.encodeDensity certificate.sourceEncoder ρ) *
          U.conjTranspose, initial⟩] := by
  have h := CertifiedRotationInstrument.correct certificate negative factors exponent magic
    ancLo ancHi bitLo bitHi _ capsule resolved initial outcomes ρ
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [List.map_cons, List.map_nil, observe]
  congr 2
  exact SelectedDataAction.rotation_quantum data injective axis _ _

#verify_clean correct

end FormalRV.Compile.SelectedRotationInstrument
