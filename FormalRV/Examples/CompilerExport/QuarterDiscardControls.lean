import FormalRV.Compile.Injection.Canonical.CanonicalQuarterDiscard
import FormalRV.Examples.CompilerExport.QuarterCapsuleControls

/-! Actual exported quarter corrections after helper discard, plus an entangled-input
reset/readout control and a check that dropping a quarter branch loses probability. -/
namespace FormalRV.CompilerExportTests.QuarterDiscardControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk QuarterCapsuleControls
open PreparationExecution PreparationObservation

theorem emitted_correct (negative : Bool) (state : State (Density (Fin (2 ^ 6)))) :
    (eval (CanonicalPreparation.sourceLeaf 3 6) [] 8 {} (capsule negative) state).map
      (List.map (CanonicalQuarterDiscard.observe (carrier negative))) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        CanonicalQuarterDiscard.output (carrier negative) negative
          (CanonicalSourceExecution.product 6 [(.z, 0)]) (first negative) (second negative)
          state a b) := by
  exact CanonicalQuarterDiscard.correct 3 6 {} (.lit (destination negative))
    (first negative) (second negative) (by cases negative <;> decide)
    ⟨negative, .lit 2, axis⟩ [(.z, 0)]
    (by change CanonicalSourceExecution.sourceWords 3 6 {} axis = some [(.z, 0)]; decide +kernel)
    (by simp) (by decide)
    (by cases negative <;>
      simp [destination, Context.index, nexpr_eval])
    (carrier negative) (carrier_found negative) [] 8 state

noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0

theorem bell_spectator : partialTrace bell = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTrace, bell, Fin.sum_univ_two, Matrix.one_apply]

theorem entangled_readout (outcome : Bool) :
    partialTrace (encodePort (projHalf σx outcome) (deliver (ket .yState) bell)) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [PreparedHelperTrace.y_readout_reset, bell_spectator, smul_smul]
  norm_num

theorem missing_branch_changes_mass {d : Type*} [Fintype d] [DecidableEq d]
    (τ : Matrix d d ℂ) (normalized : Matrix.trace τ = 1) :
    (3 / 4 : ℂ) • τ ≠ τ := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_smul, normalized] at ht
  norm_num at ht

#verify_clean emitted_correct
#verify_clean bell_spectator
#verify_clean entangled_readout
#verify_clean missing_branch_changes_mass

end FormalRV.CompilerExportTests.QuarterDiscardControls
