import FormalRV.QParamSpec.Basis.Coset.CosetPrepBasis
import Mathlib.Data.Nat.ModEq

/-!
# Full padding erases the coset residue

The existing coset preparation has a modulo `2^bits` in its proved output. At `cm = bits`,
an invertible multiplier permutes the whole register. Consequently every residue offset
prepares the same state. This accepted parameter boundary cannot support a modular-arithmetic
invariant distinguishing the cosets of zero and one.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisCosetBoundary

open Finset
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisCosetPrep

/-- A natural-number affine map modulo `q` is a permutation when its slope has an inverse. -/
theorem affine_mod_bijective (q N Ninv offset : Nat) (hq : 1 < q)
    (hinv : N * Ninv % q = 1) :
    Function.Bijective (fun x : Fin q ↦
      (⟨(offset + x.val * N) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  have ha : Nat.ModEq q (offset + x.val * N) (offset + y.val * N) :=
    congrArg Fin.val hxy
  have hm := (Nat.ModEq.add_left_cancel' offset ha).mul_right Ninv
  have hi : Nat.ModEq q (N * Ninv) 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hq] using! hinv
  have hx := hi.mul_left x.val
  have hy := hi.mul_left y.val
  simp only [Nat.mul_assoc] at hm
  have h : Nat.ModEq q x.val y.val := by
    simpa [Nat.mul_assoc] using! hx.symm.trans (hm.trans hy)
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using! h

/-- Uniform sums over the full register are independent of the affine coset offset. -/
theorem sum_affine_mod {β : Type*} [AddCommMonoid β] (f : Nat → β)
    (q N Ninv offset : Nat) (hq : 1 < q) (hinv : N * Ninv % q = 1) :
    (∑ j ∈ range q, f ((offset + j * N) % q)) = ∑ j ∈ range q, f j := by
  have h := (affine_mod_bijective q N Ninv offset hq hinv).sum_comp
    (fun j : Fin q ↦ f j.val)
  change (∑ j : Fin q, f ((offset + j.val * N) % q)) = ∑ j : Fin q, f j.val at h
  calc
    (∑ j ∈ range q, f ((offset + j * N) % q)) =
        ∑ j : Fin q, f ((offset + j.val * N) % q) :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ f ((offset + j * N) % q)) q).symm
    _ = ∑ j : Fin q, f j.val := h
    _ = ∑ j ∈ range q, f j := Fin.sum_univ_eq_sum_range f q

/-- The exact finite vector in the parsed coset preparation postcondition collapses at
`cm = bits`; this is an equality of coherent sums, not just classical supports. -/
theorem full_coset_vector (dim bits N Ninv offset regBase accBase addBase : Nat)
    (hbits : 0 < bits) (hinv : N * Ninv % 2 ^ bits = 1) :
    (∑ j ∈ range (2 ^ bits),
      f_to_vec dim (mcEnc bits regBase accBase addBase ((offset + j * N) % 2 ^ bits))) =
      ∑ j ∈ range (2 ^ bits), f_to_vec dim (mcEnc bits regBase accBase addBase j) := by
  exact sum_affine_mod (fun j ↦ f_to_vec dim (mcEnc bits regBase accBase addBase j))
    (2 ^ bits) N Ninv offset (Nat.one_lt_two_pow_iff.mpr (by omega)) hinv

/-- The existing coset circuit's state-vector action is independent of its residue at full
padding. This uses the existing gate action, Hadamard action, and coset arithmetic proof. -/
theorem coset_full_vector (dim bits N Ninv offset regBase accBase addBase : Nat)
    (hbits : 0 < bits) (hoff : offset < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) :
    uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
      (cosetGate bits bits N Ninv offset regBase accBase addBase)) *
      FormalRV.QParam.Ex1.bandMat dim regBase bits * FormalRV.QParam.Ex1.zeroKet dim =
      ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ bits) : ℂ)) •
        ∑ j ∈ range (2 ^ bits), f_to_vec dim (mcEnc bits regBase accBase addBase j) := by
  have hwt := cosetGate_wellTyped dim bits bits N Ninv offset regBase accBase addBase
    (by omega) (le_refl bits) hsrc hv hdim
  rw [Matrix.mul_assoc, FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim regBase bits (by omega),
    FormalRV.QParam.Ex1.uniformBand, Matrix.mul_smul, Matrix.mul_sum]
  rw [← full_coset_vector dim bits N Ninv offset regBase accBase addBase hbits hinv]
  apply congrArg _
  apply Finset.sum_congr rfl
  intro x hx
  rw [FormalRV.Arithmetic.uc_eval_toUCom_acts_on_basis dim _ hwt,
    cosetGate_term bits bits N Ninv offset regBase accBase addBase x (le_refl bits) hoff
      hN hinv hNi hsrc hv (mem_range.mp hx)]

/-- Two full-padding preparations with distinct residues have exactly equal density outputs
under the existing command interpreter. No output-state hypothesis is used. -/
theorem cosetCom_full_padding_independent
    (dim bits N Ninv offset₁ offset₂ regBase accBase addBase : Nat)
    (hbits : 0 < bits) (hoff₁ : offset₁ < N) (hoff₂ : offset₂ < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) :
    c_eval (cosetCom dim bits bits N Ninv offset₁ regBase accBase addBase)
        (pureOf dim (fun _ ↦ false)) =
      c_eval (cosetCom dim bits bits N Ninv offset₂ regBase accBase addBase)
        (pureOf dim (fun _ ↦ false)) := by
  let U (offset : Nat) := uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
    (cosetGate bits bits N Ninv offset regBase accBase addBase))
  have hvec : U offset₁ * FormalRV.QParam.Ex1.bandMat dim regBase bits *
      FormalRV.QParam.Ex1.zeroKet dim =
      U offset₂ * FormalRV.QParam.Ex1.bandMat dim regBase bits *
        FormalRV.QParam.Ex1.zeroKet dim :=
    (coset_full_vector dim bits N Ninv offset₁ regBase accBase addBase hbits hoff₁ hN
      hinv hNi hsrc hv hdim).trans
      (coset_full_vector dim bits N Ninv offset₂ regBase accBase addBase hbits hoff₂ hN
        hinv hNi hsrc hv hdim).symm
  have hout (offset : Nat) :
      c_eval (cosetCom dim bits bits N Ninv offset regBase accBase addBase)
          (pureOf dim (fun _ ↦ false)) =
        (U offset * FormalRV.QParam.Ex1.bandMat dim regBase bits *
          FormalRV.QParam.Ex1.zeroKet dim) *
        (U offset * FormalRV.QParam.Ex1.bandMat dim regBase bits *
          FormalRV.QParam.Ex1.zeroKet dim)ᴴ := by
    have hwt := cosetGate_wellTyped dim bits bits N Ninv offset regBase accBase addBase
      (by omega) (le_refl bits) hsrc hv hdim
    change c_eval (gateCom dim _) (c_eval (FormalRV.QParam.Ex1.hBandCom dim regBase bits) _) = _
    rw [FormalRV.QParam.Ex1.c_eval_hBandCom, c_eval_gateCom_conj _ hwt]
    simp only [U, pureOf, FormalRV.QParam.Ex1.zeroKet, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hout, hout, hvec]

#verify_clean affine_mod_bijective
#verify_clean sum_affine_mod
#verify_clean full_coset_vector
#verify_clean coset_full_vector
#verify_clean cosetCom_full_padding_independent

end FormalRV.QParamSpec.BasisCosetBoundary
