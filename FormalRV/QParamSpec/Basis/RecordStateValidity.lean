import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.Basis.RecordMixture

/-!
# Validity of pure densities and release-record mixtures

This module gives normalization adapters for the pure densities and the release-record mixture, stated
against the shared `ValidState` definition unchanged. `pure_validState` shows a pure density is valid,
`mix_posSemidef` and `trace_mix` give positivity and the trace of the record mixture, and
`normalized_mix_validState` concludes that the normalized mixture is a valid state.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisRecordStateValidity

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParamSpec.Basis

/-- Unit squared column norm gives the existing normalized pure density. -/
theorem pure_validState (dim : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hnorm : (∑ i, Complex.normSq (ψ i 0)) = 1) :
    ValidState (ψ * ψ.conjTranspose) := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose ψ, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  exact_mod_cast hnorm

/-- The existing unnormalized record mixture preserves positivity. -/
theorem mix_posSemidef (dim : Nat) (records : List Nat) (ρ : DensityMat dim)
    (hρ : ρ.PosSemidef) : (mix dim records ρ).PosSemidef := by
  induction records with
  | nil => simpa only [mix_nil] using! hρ
  | cons w records ih =>
    rw [mix_cons]
    apply ih.add
    simpa only [xConj, Matrix.conjTranspose_conjTranspose,
      pad_u_conjTranspose, σx_conjTranspose] using!
      ih.conjTranspose_mul_mul_same (pad_u dim w σx).conjTranspose

/-- Each in-range release record contributes its two existing mask branches. -/
theorem trace_mix (dim : Nat) (records : List Nat)
    (hr : ∀ w ∈ records, w < dim) (ρ : DensityMat dim) :
    Matrix.trace (mix dim records ρ) = (2 : ℂ) ^ records.length * Matrix.trace ρ := by
  induction records with
  | nil => simp only [mix_nil, List.length_nil, pow_zero, one_mul]
  | cons w records ih =>
    have hw : w < dim := hr w List.mem_cons_self
    have hx := c_eval_trace_preserving
      (ComOK.embedU (u := BaseUCom.X w) (UCom.WellTyped.app1 hw))
      (mix dim records ρ)
    have hx' : Matrix.trace (xConj dim w (mix dim records ρ)) =
        Matrix.trace (mix dim records ρ) := by
      simpa only [xConj, c_eval, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
        using! hx
    rw [mix_cons, Matrix.trace_add, hx',
      ih (fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)), List.length_cons, pow_succ]
    ring

/-- Normalizing the existing saved-record mixture preserves physical validity. -/
theorem normalized_mix_validState (dim : Nat) (records : List Nat)
    (hr : ∀ w ∈ records, w < dim) (ρ : DensityMat dim) (hρ : ValidState ρ) :
    ValidState ((1 / 2 : ℂ) ^ records.length • mix dim records ρ) := by
  refine ⟨(mix_posSemidef dim records ρ hρ.1).smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, trace_mix dim records hr ρ, hρ.2, mul_one, smul_eq_mul,
    ← mul_pow]
  norm_num

#verify_clean pure_validState
#verify_clean mix_posSemidef
#verify_clean trace_mix
#verify_clean normalized_mix_validState

end FormalRV.QParamSpec.BasisRecordStateValidity
