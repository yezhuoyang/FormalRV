import FormalRV.Compile.Injection.Canonical.CanonicalTComposition
import FormalRV.Compile.Injection.Canonical.CanonicalTResetChannel
import FormalRV.Examples.CompilerExport.FullInjectionCertificate

/-! Complete exported T/Tdag syntax at its actual five/six-wire capacities. Positive T
does not require the unused repair port. Branch counts include only executed quarter capsules. -/
namespace FormalRV.CompilerExportTests.TCompositionControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk
open ObservedPreparationExecution CanonicalSourceExecution CanonicalTComposition

def width (negative : Bool) := FullInjectionCertificate.sourceWidth negative

def tCarrier (negative : Bool) : LogicalCarrier (Fin (2 ^ width negative)) .tState :=
  ⟨2 ^ (width negative - 3 - 1) * 2 ^ 3,
    CanonicalPreparation.partition (width negative) 3 1 (by cases negative <;> decide)⟩

def yDestination (negative repair : Bool) : Nat := if negative && repair then 2 else 1

def yCarrier (negative repair : Bool) : LogicalCarrier (Fin (2 ^ width negative)) .yState :=
  ⟨2 ^ (width negative - (3 + yDestination negative repair) - 1) *
      2 ^ (3 + yDestination negative repair),
    CanonicalPreparation.partition (width negative) (3 + yDestination negative repair) 1
      (by cases negative <;> cases repair <;> decide)⟩

theorem t_found (negative : Bool) :
    CanonicalPreparation.carrier 3 (width negative) .tState 0 = some (tCarrier negative) := by
  cases negative <;> rfl

theorem y_found (negative repair : Bool) :
    CanonicalPreparation.carrier 3 (width negative) .yState (yDestination negative repair) =
      some (yCarrier negative repair) := by
  cases negative <;> cases repair <;> rfl

noncomputable def prefixState (negative : Bool) (state : State (Density (Fin (2 ^ width negative))))
    (a b : Bool) : State (Density (Fin (2 ^ width negative))) :=
  ExternalInjectionBranches.branch
    (product (width negative) [(.z, 0)] * pad_u (width negative) (width negative - 3 - 1) σz)
    (pad_u (width negative) (width negative - 3 - 1) σx)
    (product (width negative) [(.z, 0)]) (.m, 0) (.m, 1)
    { state with quantum := (tCarrier negative).carrier.targetChannel state.quantum } a b

noncomputable def outputs (negative : Bool) (state : State (Density (Fin (2 ^ width negative)))) :=
  ([false, true].flatMap fun a ↦ [false, true].map (prefixState negative state a)).flatMap
    (tailOutputs (yCarrier negative false) (yCarrier negative true) 4 5 negative
      (product (width negative) [(.z, 0)]))

theorem source_composed (negative : Bool) (state : State (Density (Fin (2 ^ width negative)))) :
    eval (CanonicalPreparation.sourceLeaf 3 (width negative))
      (FullInjectionCertificate.source negative).gadgets 8 {}
      ((FullInjectionCertificate.source negative).progBody.getD .nop) state =
      .ok (outputs negative state) := by
  rw [FullInjectionCertificate.source_capsule]
  exact CanonicalTComposition.correct 3 (width negative) {} (.lit 0) (.lit 1) (.lit 2)
    ⟨negative, .lit 3, [⟨.lit 0, .z, .q⟩]⟩ [(.z, 0)]
    (by
      change sourceWords 3 (width negative) {} [⟨.lit 0, .z, .q⟩] = some [(.z, 0)]
      cases negative <;> decide +kernel)
    (by cases negative <;> simp [width, FullInjectionCertificate.sourceWidth,
      FullInjectionCertificate.resources]) (by decide)
    (by simp [Context.index, nexpr_eval])
    (by intro _; simp [Context.index, nexpr_eval])
    (tCarrier negative) (yCarrier negative false) (yCarrier negative true)
    (t_found negative) (by cases negative <;> rfl)
    (by cases negative <;> intro h; cases h; rfl)
    (FullInjectionCertificate.source negative).gadgets 8 state

theorem branch_count (negative : Bool) (state : State (Density (Fin (2 ^ width negative)))) :
    (eval (CanonicalPreparation.sourceLeaf 3 (width negative))
      (FullInjectionCertificate.source negative).gadgets 8 {}
      ((FullInjectionCertificate.source negative).progBody.getD .nop) state).map List.length =
      .ok (if negative then 40 else 10) := by
  rw [source_composed]
  apply congrArg Except.ok
  exact CanonicalTComposition.output_count _ _ _ _ negative _ _ _ _

theorem unused_repair_unavailable :
    CanonicalPreparation.carrier 3 (width false) .yState 2 = none := by
  decide +kernel

theorem skipped_correction (state : State (Density (Fin (2 ^ width false)))) (second : Bool) :
    tailOutputs (yCarrier false false) (yCarrier false true) 4 5 false
      (product (width false) [(.z, 0)]) (prefixState false state false second) =
      [prefixState false state false second] := by
  apply skipped_tail
  exact (ExternalInjectionBranches.branch_records _ _ _ (.m, 0) (.m, 1)
    (by decide) _ false second).1

theorem corrected_prefix (negative a b : Bool)
    (state : State (Density (Fin (2 ^ width negative)))) :
    CanonicalHelperDiscard.forget (CanonicalTResetChannel.yReference (tCarrier negative))
      (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product (width negative) [(.z, 0)]))
        (prefixState negative state a b)).quantum =
      (1 / 4 : ℂ) • CanonicalHelperDiscard.forget
        (CanonicalTResetChannel.yReference (tCarrier negative))
        (conjBy (rotOf (Real.pi / 8) (product (width negative) [(.z, 0)])) state.quantum) := by
  exact CanonicalTResetChannel.branch_discard 3 (width negative) 0 [(.z, 0)]
    (by cases negative <;> simp [width, FullInjectionCertificate.sourceWidth,
      FullInjectionCertificate.resources]) (by decide) (by simp) (tCarrier negative)
    (t_found negative) (.m, 0) (.m, 1) (by decide) state.records a b state.quantum

theorem qec_observed_composed (negative : Bool) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool)
    (ρ : AddressedPauliMatrix.Density (FullInjectionCertificate.certificate negative).inputWidth) :
    FullInjectionCertificate.observed negative initial outcomes ρ =
      outputs negative
        ⟨EncodingIsometry.encodeDensity
          (FullInjectionCertificate.certificate negative).sourceEncoder ρ, initial⟩ := by
  have hs := FullInjectionCertificate.source_execution negative initial outcomes ρ
  have hc : CheckedExecution.sourceContext {} = ({} : Context) := by
    change Context.mk [] [] (fun i ↦ some (0 + i)) = Context.mk [] [] some
    simp only [Nat.zero_add]
  have he := congrArg (fun ctx : Context ↦
    eval (CanonicalPreparation.sourceLeaf 3 (width negative))
      (FullInjectionCertificate.source negative).gadgets 8 ctx
      ((FullInjectionCertificate.source negative).progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity
        (FullInjectionCertificate.certificate negative).sourceEncoder ρ, initial⟩) hc
  exact Except.ok.inj (hs.symm.trans (he.trans (source_composed negative _)))

private def errorPrefix : Result Nat :=
  .ok [⟨0, fun _ _ ↦ false⟩, ⟨1, fun _ _ ↦ false⟩]

private def errorStep : Step Nat := fun state ↦
  if state.quantum = 0 then .ok [state] else .error .unsupportedLeaf

private def errorContinuation : Step Nat := fun _ ↦ .error (.callFuel "continuation")

theorem reassociation_changes_error :
    follow (follow errorPrefix errorStep) errorContinuation ≠
      follow errorPrefix (fun state ↦ follow (errorStep state) errorContinuation) := by
  simp [errorPrefix, errorStep, errorContinuation, follow, collect]

#verify_clean t_found
#verify_clean y_found
#verify_clean source_composed
#verify_clean branch_count
#verify_clean unused_repair_unavailable
#verify_clean skipped_correction
#verify_clean corrected_prefix
#verify_clean qec_observed_composed
#verify_clean reassociation_changes_error

end FormalRV.CompilerExportTests.TCompositionControls
