import FormalRV.Compile.Injection.CertifiedInjectionInstrument
import FormalRV.Examples.CompilerExport.DataDiscardControls
import FormalRV.Examples.CompilerExport.InjectionAxisCertificate

/-! Actual complete emitted QEC instruments for both signs and repeated/cancelling axes.
All three logical input qubits and the initial classical store are arbitrary. -/
namespace FormalRV.CompilerExportTests.InjectionInstrumentControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Framework Instrument
open CanonicalSourceExecution ObservedPreparationExecution
open TCompositionControls DataDiscardControls

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem qec_instrument (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (Fin (2 ^ 3))) :
    (FullInjectionCertificate.observed negative initial outcomes
      (ρ.submatrix (inputIndex negative) (inputIndex negative))).map
        (CanonicalDataDiscard.observe (data negative)) =
      InjectionRecordInstrument.ideal negative (product 3 [(.z, 0)]) ⟨ρ, initial⟩ := by
  have h := (CertifiedInjectionInstrument.correct (FullInjectionCertificate.certificate negative)
    (data negative) (injective negative) [(.z, 0)]
    (CanonicalCompatibleAxes.of_distinct (by decide))
    (.lit 0) (.lit 1) (.lit 2) ⟨negative, .lit 3, [⟨.lit 0, .z, .q⟩]⟩
    (by cases negative <;> decide +kernel)
    (outside negative 0) (outside negative 1) (fun _ ↦ outside negative 2)
    (tCarrier negative) (yCarrier negative false) (yCarrier negative true)
    (t_found negative) (by cases negative <;> rfl)
    (by cases negative <;> intro h; cases h; rfl)
    (FullInjectionCertificate.source_capsule negative) initial outcomes
    (ρ.submatrix (inputIndex negative) (inputIndex negative))).2
  exact h.trans (congrArg (InjectionRecordInstrument.ideal negative (product 3 [(.z, 0)]))
    (congrArg₂ State.mk (input_recovers negative ρ) rfl))

def selectedAxis (cancel : Bool) : List (FormalRV.PPM.Prog.PKind × Fin 3) :=
  if cancel then [(.z, 0), (.z, 0)] else [(.z, 0), (.z, 0), (.z, 0)]

theorem compatible (cancel : Bool) : CanonicalCompatibleAxes.Compatible (selectedAxis cancel) := by
  cases cancel <;> simp [CanonicalCompatibleAxes.Compatible, selectedAxis]

def axisInputIndex (cancel negative : Bool) :
    Fin (2 ^ (InjectionAxisCertificate.certificate cancel negative).inputWidth) ≃ Fin (2 ^ 3) :=
  finCongr (congrArg (2 ^ ·) (InjectionAxisCertificate.declared_input cancel negative))

theorem axis_input_recovers (cancel negative : Bool) (ρ : Density (Fin (2 ^ 3))) :
    CanonicalDataDiscard.quantum (data negative)
      (EncodingIsometry.encodeDensity
        (InjectionAxisCertificate.certificate cancel negative).sourceEncoder
        (ρ.submatrix (axisInputIndex cancel negative) (axisInputIndex cancel negative))) = ρ := by
  exact SelectedDataAction.canonical_initial (width negative) _ 3
    ((InjectionAxisCertificate.certificate cancel negative).inputBounds.trans
      (InjectionAxisCertificate.certificate cancel negative).capacity)
    (by cases negative <;> decide) (InjectionAxisCertificate.declared_input cancel negative) ρ

theorem axis_qec_instrument (cancel negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (Fin (2 ^ 3))) :
    (InjectionAxisCertificate.observed cancel negative initial outcomes
      (ρ.submatrix (axisInputIndex cancel negative) (axisInputIndex cancel negative))).map
        (CanonicalDataDiscard.observe (data negative)) =
      InjectionRecordInstrument.ideal negative
        (product 3 (SelectedDataAction.words id (selectedAxis cancel))) ⟨ρ, initial⟩ := by
  have h := (CertifiedInjectionInstrument.correct
    (InjectionAxisCertificate.certificate cancel negative)
    (data negative) (injective negative) (selectedAxis cancel) (compatible cancel)
    (.lit 0) (.lit 1) (.lit 2) ⟨negative, .lit 3, InjectionAxisCertificate.axis cancel⟩
    (by cases cancel <;> cases negative <;> decide +kernel)
    (outside negative 0) (outside negative 1) (fun _ ↦ outside negative 2)
    (tCarrier negative) (yCarrier negative false) (yCarrier negative true)
    (t_found negative) (by cases negative <;> rfl)
    (by cases negative <;> intro h; cases h; rfl)
    (InjectionAxisCertificate.source_capsule cancel negative) initial outcomes
    (ρ.submatrix (axisInputIndex cancel negative) (axisInputIndex cancel negative))).2
  exact h.trans (congrArg (InjectionRecordInstrument.ideal negative
    (product 3 (SelectedDataAction.words id (selectedAxis cancel))))
      (congrArg₂ State.mk (axis_input_recovers cancel negative ρ) rfl))

#verify_clean qec_instrument
#verify_clean compatible
#verify_clean axis_input_recovers
#verify_clean axis_qec_instrument

end FormalRV.CompilerExportTests.InjectionInstrumentControls
