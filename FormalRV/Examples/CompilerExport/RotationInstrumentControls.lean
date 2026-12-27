import FormalRV.Compile.Injection.Selected.SelectedRotationInstrument
import FormalRV.Examples.CompilerExport.RotationCertificate

/-! All symbolic exponent values, both signs and both emitted axes implement the exact
three-qubit unitary on arbitrary inputs, with the caller's entire record store unchanged. -/
namespace FormalRV.CompilerExportTests.RotationInstrumentControls

open FormalRV.Compile FormalRV.QParamPPM Instrument
open AddressedPauliMatrix CanonicalSourceExecution RotationCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def data := CanonicalPreparationChart.fromBound 3 0 3 (by decide)

def ports := CanonicalPreparationChart.boundedPorts 3 0 3 (by decide)

theorem injective : Function.Injective ports := by
  intro i j he
  apply Fin.ext
  simpa only [ports, CanonicalPreparationChart.boundedPorts, Nat.zero_add] using! congrArg Fin.val he

def axis (cancel : Bool) : List (FormalRV.PPM.Prog.PKind × Fin 3) :=
  if cancel then [(.y, 0), (.y, 0)] else [(.x, 0), (.y, 1), (.z, 2)]

theorem declared_input (negative cancel : Bool) (exponent : Nat) :
    (certificate negative cancel exponent).inputWidth = 3 := by
  have hs : (source negative cancel).progQubits = some (.lit 3) := by
    cases negative <;> cases cancel <;> rfl
  have hd := Option.some.inj ((certificate negative cancel exponent).declared_eq.symm.trans hs)
  change (certificate negative cancel exponent).declared.eval _ _ = 3
  rw [hd]
  rfl

def inputIndex (negative cancel : Bool) (exponent : Nat) :
    Fin (2 ^ (certificate negative cancel exponent).inputWidth) ≃ Fin (2 ^ 3) :=
  finCongr (congrArg (2 ^ ·) (declared_input negative cancel exponent))

theorem input_recovers (negative cancel : Bool) (exponent : Nat) (ρ : Density 3) :
    CanonicalDataDiscard.quantum data
      (EncodingIsometry.encodeDensity (certificate negative cancel exponent).sourceEncoder
        (ρ.submatrix (inputIndex negative cancel exponent) (inputIndex negative cancel exponent))) =
      ρ :=
  SelectedDataAction.canonical_initial 3 _ 3
    ((certificate negative cancel exponent).inputBounds.trans
      (certificate negative cancel exponent).capacity)
    (by decide) (declared_input negative cancel exponent) ρ

theorem qec_instrument (negative cancel : Bool) (exponent : Nat)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool) (ρ : Density 3) :
    (CertifiedRotationInstrument.observed (certificate negative cancel exponent) initial outcomes
      (ρ.submatrix (inputIndex negative cancel exponent) (inputIndex negative cancel exponent))).map
        (CanonicalDataDiscard.observe data) =
      [⟨let U := FormalRV.PauliRotation.rotOf (RotationPrimitive.angle negative exponent)
          (product 3 (SelectedDataAction.words id (axis cancel)))
        U * ρ * U.conjTranspose, initial⟩] := by
  have capsule : (source negative cancel).progBody = some
      (.ppmRot negative (factors cancel) (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0)
        (.lit 4)) := by cases negative <;> cases cancel <;> rfl
  have resolved : sourceWords 3 3 (CheckedExecution.sourceContext (environment exponent))
      (factors cancel) = some (SelectedDataAction.words ports (axis cancel)) := by
    cases cancel <;>
      simp [sourceWords, sourceWord, factors, ports, axis, SelectedDataAction.words,
        CanonicalPreparationChart.boundedPorts, CheckedExecution.sourceContext, environment,
        Instrument.Context.site, Instrument.Context.index,
        nexpr_eval,
        Except.toOption]
  have h := (SelectedRotationInstrument.correct (certificate negative cancel exponent)
    data injective (axis cancel) negative (factors cancel) (.var "e") (.lit 5)
    (.lit 0) (.lit 2) (.lit 0) (.lit 4) capsule resolved initial outcomes
    (ρ.submatrix (inputIndex negative cancel exponent) (inputIndex negative cancel exponent))).2
  rw [input_recovers] at h
  exact h

theorem target_execution (negative cancel : Bool) (exponent : Nat)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density 3) :
    GuardedTargetExecution.denote
      (CursorFileExecution.leaf (certificate negative cancel exponent).structural)
      (target negative cancel).gadgets 256 8 (CheckedExecution.targetContext (environment exponent))
      (target negative cancel).body
      ⟨EncodingIsometry.encodeDensity (certificate negative cancel exponent).encoder
        (ρ.submatrix (inputIndex negative cancel exponent) (inputIndex negative cancel exponent)),
        outcomes⟩ =
      .ok ((CertifiedRotationInstrument.outputs (certificate negative cancel exponent) outcomes
        (ρ.submatrix (inputIndex negative cancel exponent)
          (inputIndex negative cancel exponent))).map GuardedObservation.State.physical) :=
  ((certificate negative cancel exponent).correct (fun _ _ ↦ false) outcomes _).1

#verify_clean injective
#verify_clean declared_input
#verify_clean input_recovers
#verify_clean qec_instrument
#verify_clean target_execution

end FormalRV.CompilerExportTests.RotationInstrumentControls
