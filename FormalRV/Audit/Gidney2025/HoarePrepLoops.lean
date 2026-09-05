import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Basis.PhaseBandBasis

/-!
# Preparation loops through the common Hoare rules

These adapters use the existing H-band and Rz commands and matrix products. Each cell consumes
the existing `c_eval_embedU` equation; `Triple.range` composes the loop. No command or matrix
semantics is introduced here. The gradient preparation composes these two loops with `seq`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoarePrepLoops

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPhaseBand
open FormalRV.QParam.Ex1W
open Matrix

/-- The H-loop carries the exact intermediate density matrix as its invariant. -/
theorem hband (dim : Nat) (wire : Nat → Nat) (n : Nat) (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (hBandComW dim wire n)
      (fun σ ↦ σ = bandMatW dim wire n * ρ * (bandMatW dim wire n)ᴴ) := by
  have h := Triple.range
    (fun k ↦ Com.embedU (BaseUCom.H (wire k) : BaseUCom dim))
    (fun k σ ↦ σ = bandMatW dim wire k * ρ * (bandMatW dim wire k)ᴴ) n
    (fun k _ ↦ Triple.exactState (by
      rw [c_eval_embedU, uc_eval_H_eq_padW]
      change _ = (pad_u dim (wire k) hMatrix * bandMatW dim wire k) * ρ *
        (pad_u dim (wire k) hMatrix * bandMatW dim wire k)ᴴ
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]))
  rw [← hBandComW_eq_foldl] at h
  simpa only [bandMatW, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h

/-- The rotation loop preserves every intermediate phase through the existing matrix product. -/
theorem rotations (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (n : Nat)
    (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (rzCom dim wire θ n)
      (fun σ ↦ σ = rzMat dim wire θ n * ρ * (rzMat dim wire θ n)ᴴ) := by
  have h := Triple.range
    (fun k ↦ Com.embedU (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim))
    (fun k σ ↦ σ = rzMat dim wire θ k * ρ * (rzMat dim wire θ k)ᴴ) n
    (fun k _ ↦ Triple.exactState (by
      rw [c_eval_embedU, rzMat_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]))
  rw [← rzCom_eq_foldl] at h
  simpa only [rzMat_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h

/-- The two preparation loops meet at the same intermediate state. -/
theorem hband_rotations (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (n : Nat)
    (ρ : DensityMat dim) :
    Triple (fun σ ↦ σ = ρ) (Com.useq (hBandComW dim wire n) (rzCom dim wire θ n))
      (fun σ ↦ σ = (rzMat dim wire θ n * bandMatW dim wire n) * ρ *
        (rzMat dim wire θ n * bandMatW dim wire n)ᴴ) := by
  have h := Triple.seq (hband dim wire n ρ)
    (rotations dim wire θ n (bandMatW dim wire n * ρ * (bandMatW dim wire n)ᴴ))
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

end FormalRV.Audit.Gidney2025.HoarePrepLoops
