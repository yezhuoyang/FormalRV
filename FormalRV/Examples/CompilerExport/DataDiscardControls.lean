import FormalRV.Compile.Injection.Selected.SelectedDataAction
import FormalRV.Compile.Injection.Selected.SelectedTChannel
import FormalRV.Examples.CompilerExport.TCompositionControls

/-! One three-qubit observation for the actual five/six-wire injection examples. Both
executed and skipped helpers are absent from the observed quantum register. -/
namespace FormalRV.CompilerExportTests.DataDiscardControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk
open TCompositionControls CanonicalSourceExecution
open FormalRV.Shor.Program.GateLang
open scoped Kronecker

def data (negative : Bool) := CanonicalPreparationChart.fromBound (width negative) 0 3
  (by cases negative <;> decide)

def ports (negative : Bool) := CanonicalPreparationChart.boundedPorts (width negative) 0 3
  (by cases negative <;> decide)

theorem injective (negative : Bool) : Function.Injective (ports negative) := by
  intro i j he
  apply Fin.ext
  simpa only [ports, CanonicalPreparationChart.boundedPorts, Nat.zero_add] using! congrArg Fin.val he

theorem outside (negative : Bool) (destination : Nat) :
    ∀ i, (ports negative i).val ≠ 3 + destination := by
  intro i
  change 0 + i.val ≠ 3 + destination
  omega

theorem rotation (negative : Bool) (θ : ℝ) (ρ : Density (Fin (2 ^ width negative))) :
    CanonicalDataDiscard.quantum (data negative)
      (conjBy (rotOf θ (product (width negative) [(.z, 0)])) ρ) =
      conjBy (rotOf θ (product 3 [(.z, 0)])) (CanonicalDataDiscard.quantum (data negative) ρ) := by
  exact SelectedDataAction.rotation_quantum (data negative) (injective negative) [(.z, 0)] θ ρ

theorem t_prefix_ideal (negative a b : Bool)
    (state : State (Density (Fin (2 ^ width negative)))) :
    CanonicalDataDiscard.quantum (data negative)
      (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product (width negative) [(.z, 0)]))
        (prefixState negative state a b)).quantum =
      (1 / 4 : ℂ) • conjBy (rotOf (Real.pi / 8) (product 3 [(.z, 0)]))
        (CanonicalDataDiscard.quantum (data negative) state.quantum) := by
  have he := CanonicalDataDiscard.t_prefix (data negative) (injective negative) 3 0
    (outside negative 0) [(.z, 0)]
    (by cases negative <;> simp [width, FullInjectionCertificate.sourceWidth,
      FullInjectionCertificate.resources]) (by decide) (by simp) (tCarrier negative)
    (t_found negative) (.m, 0) (.m, 1) (by decide) state.records a b state.quantum
  dsimp only at he
  rw [rotation] at he
  exact he

theorem quarter_ideal (negative repair : Bool)
    (state : State (Density (Fin (2 ^ width negative)))) :
    (eval (CanonicalPreparation.sourceLeaf 3 (width negative))
      (FullInjectionCertificate.source negative).gadgets 8 {}
      (quarterRot (.lit (yDestination negative repair)) 2 3
        ⟨repair, .lit 2, [⟨.lit 0, .z, .q⟩]⟩) state).map
          (List.map (CanonicalDataDiscard.observe (data negative))) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        (⟨(1 / 4 : ℂ) • conjBy
          (rotOf (if repair then -(Real.pi / 4) else Real.pi / 4) (product 3 [(.z, 0)]))
          (CanonicalDataDiscard.quantum (data negative) state.quantum),
          ((state.write .m 2 a).write .m 3 b).records⟩ : State (Density (Fin (2 ^ 3))))) := by
  rw [CanonicalDataDiscard.quarter_correct (data negative) (injective negative) 3 {}
    (.lit (yDestination negative repair)) (outside negative _) 2 3 (by decide)
    ⟨repair, .lit 2, [⟨.lit 0, .z, .q⟩]⟩ [(.z, 0)]
    (by
      change sourceWords 3 (width negative) {} [⟨.lit 0, .z, .q⟩] = some [(.z, 0)]
      cases negative <;> decide +kernel)
    (by cases negative <;> simp [width, FullInjectionCertificate.sourceWidth,
      FullInjectionCertificate.resources]) (by decide)
    (by cases negative <;> cases repair <;> simp [Context.index, nexpr_eval, yDestination])
    (yCarrier negative repair) (y_found negative repair)]
  simp only [CanonicalDataDiscard.quarterOutput, rotation]

theorem repeated_ordered_product (negative : Bool) :
    (product (width negative) [(.x, 0), (.y, 0), (.z, 1), (.z, 1)]).submatrix
      (data negative).index (data negative).index =
      (1 : Matrix _ _ ℂ) ⊗ₖ product 3 [(.x, 0), (.y, 0), (.z, 1), (.z, 1)] := by
  exact SelectedDataAction.product (data negative) (injective negative)
    [(.x, 0), (.y, 0), (.z, 1), (.z, 1)]

theorem overlapping_helper_excluded (negative : Bool) :
    ¬ (∀ i, (ports negative i).val ≠ 0) := by
  intro h
  exact h 0 rfl

theorem full_source_ideal (negative : Bool)
    (state : State (Density (Fin (2 ^ width negative)))) :
    (eval (CanonicalPreparation.sourceLeaf 3 (width negative))
      (FullInjectionCertificate.source negative).gadgets 8 {}
      ((FullInjectionCertificate.source negative).progBody.getD .nop) state).map
        (SelectedTChannel.total (data negative)) =
      .ok (conjBy (rotOf (if negative then -(Real.pi / 8) else Real.pi / 8)
        (product 3 [(.z, 0)])) (CanonicalDataDiscard.quantum (data negative) state.quantum)) := by
  rw [FullInjectionCertificate.source_capsule]
  exact SelectedTChannel.correct (data negative) (injective negative) [(.z, 0)] (by decide)
    3 {} (.lit 0) (.lit 1) (.lit 2) ⟨negative, .lit 3, [⟨.lit 0, .z, .q⟩]⟩
    (by
      change sourceWords 3 (width negative) {} [⟨.lit 0, .z, .q⟩] = some [(.z, 0)]
      cases negative <;> decide +kernel)
    (outside negative 0) (outside negative 1) (fun _ ↦ outside negative 2)
    (tCarrier negative) (yCarrier negative false) (yCarrier negative true)
    (t_found negative) (by cases negative <;> rfl)
    (by cases negative <;> intro h; cases h; rfl)
    (FullInjectionCertificate.source negative).gadgets 8 state

theorem qec_data_channel (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool)
    (ρ : AddressedPauliMatrix.Density (FullInjectionCertificate.certificate negative).inputWidth) :
    SelectedTChannel.total (data negative)
      (FullInjectionCertificate.observed negative initial outcomes ρ) =
      conjBy (rotOf (if negative then -(Real.pi / 8) else Real.pi / 8) (product 3 [(.z, 0)]))
        (CanonicalDataDiscard.quantum (data negative)
          (EncodingIsometry.encodeDensity
            (FullInjectionCertificate.certificate negative).sourceEncoder ρ)) := by
  rw [qec_observed_composed]
  have he := full_source_ideal negative
    ⟨EncodingIsometry.encodeDensity (FullInjectionCertificate.certificate negative).sourceEncoder ρ,
      initial⟩
  rw [source_composed] at he
  exact Except.ok.inj he

theorem input_width (negative : Bool) :
    (FullInjectionCertificate.certificate negative).inputWidth = 3 :=
  FullInjectionCertificate.declared_input negative

def inputIndex (negative : Bool) :
    Fin (2 ^ (FullInjectionCertificate.certificate negative).inputWidth) ≃ Fin (2 ^ 3) :=
  finCongr (congrArg (2 ^ ·) (input_width negative))

theorem input_recovers (negative : Bool) (ρ : Density (Fin (2 ^ 3))) :
    CanonicalDataDiscard.quantum (data negative)
      (EncodingIsometry.encodeDensity
        (FullInjectionCertificate.certificate negative).sourceEncoder
        (ρ.submatrix (inputIndex negative) (inputIndex negative))) = ρ := by
  exact SelectedDataAction.canonical_initial (width negative) _ 3
    ((FullInjectionCertificate.certificate negative).inputBounds.trans
      (FullInjectionCertificate.certificate negative).capacity)
    (by cases negative <;> decide) (input_width negative) ρ

theorem qec_ideal (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (Fin (2 ^ 3))) :
    SelectedTChannel.total (data negative)
      (FullInjectionCertificate.observed negative initial outcomes
        (ρ.submatrix (inputIndex negative) (inputIndex negative))) =
      conjBy (rotOf (if negative then -(Real.pi / 8) else Real.pi / 8)
        (product 3 [(.z, 0)])) ρ := by
  rw [qec_data_channel, input_recovers]

#verify_clean injective
#verify_clean outside
#verify_clean rotation
#verify_clean t_prefix_ideal
#verify_clean quarter_ideal
#verify_clean repeated_ordered_product
#verify_clean overlapping_helper_excluded
#verify_clean full_source_ideal
#verify_clean qec_data_channel
#verify_clean input_width
#verify_clean input_recovers
#verify_clean qec_ideal

end FormalRV.CompilerExportTests.DataDiscardControls
