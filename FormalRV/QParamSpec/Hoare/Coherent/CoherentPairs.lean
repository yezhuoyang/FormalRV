import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Basis.ForgetMix
import FormalRV.Verifier.ProofGate

/-!
# Polarized source rows across amplitude tables

This module polarizes proved source rows to retain cross terms between different amplitude tables, using
the shared channel and marginal semantics. The steps are `outer_polarization`,
`linear_pair_of_pure_family`, `marginal_pair_of_pure_family` and `BlockAt.pair_of_linear_kets`. It does
not turn basis support into phase correctness, or discard a spectator that the caller needs to retain.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisForget
open Matrix

/-- The polarization identity previously used privately by the GE2021 segmented lookup. -/
theorem outer_polarization {dim : Nat} (x y : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    x * yᴴ = (1 / 2 : ℂ) • ((x + y) * (x + y)ᴴ) +
      (Complex.I / 2) • ((x + Complex.I • y) * (x + Complex.I • y)ᴴ) +
      (-(1 + Complex.I) / 2) • (x * xᴴ) +
      (-(1 + Complex.I) / 2) • (y * yᴴ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three]
  ring

/-- Polarization applies to any two linear observations of the source families. -/
theorem linear_pair_of_pure_family {A : Type*} [AddCommMonoid A] [Module ℂ A]
    {dim : Nat} (L R : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (input output : A →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hrow : ∀ a, L (input a * (input a)ᴴ) = R (output a * (output a)ᴴ)) (a b : A) :
    L (input a * (input b)ᴴ) = R (output a * (output b)ᴴ) := by
  have hp := hrow (a + b)
  have hi := hrow (a + Complex.I • b)
  simp only [map_add, map_smul] at hp hi
  conv_lhs => rw [outer_polarization (input a) (input b)]
  simp only [map_add, map_smul, hp, hi, hrow a, hrow b]
  conv_rhs => rw [outer_polarization (output a) (output b)]
  simp only [map_add, map_smul]

/-- A coherent row for every amplitude table determines all pairs, including their phases.
Both ket families must be linear in the same amplitude binder. -/
theorem marginal_pair_of_pure_family {A : Type*} [AddCommMonoid A] [Module ℂ A]
    {dim : Nat} (C : BaseCom dim) (rs : List Nat)
    (input output : A →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hrow : ∀ a, forgetRest dim rs (c_eval C (input a * (input a)ᴴ)) =
      forgetRest dim rs (output a * (output a)ᴴ)) (a b : A) :
    forgetRest dim rs (c_eval C (input a * (input b)ᴴ)) =
      forgetRest dim rs (output a * (output b)ᴴ) := by
  let L : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := fun rho ↦ forgetRest dim rs (c_eval C rho)
      map_add' := fun x y ↦ by simp only [c_eval_add, BasisForget.forgetRest_add]
      map_smul' := fun k x ↦ by
        simp only [c_eval_smul, BasisForget.forgetRest_smul, RingHom.id_apply] }
  let R : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := forgetRest dim rs
      map_add' := BasisForget.forgetRest_add dim rs
      map_smul' := BasisForget.forgetRest_smul dim rs }
  exact linear_pair_of_pure_family L R input output hrow a b

/-- Consume the actual parsed assumes/ensures at four amplitude instances. The fixed
discard set is checked against the source postcondition, rather than inferred from a name. -/
theorem BlockAt.pair_of_linear_kets {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (context : A → Ctx)
    (C : BaseCom dim) (pre post : Assertion) (rs : List Nat)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (input output : A →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hin : ∀ a, Ket.toVec de fuel (context a) dim pre.ket = input a)
    (hout : ∀ a, Ket.toVec de fuel (context a) dim post.ket = output a)
    (hrest : ∀ a, restWires dim (Ket.wires de fuel (context a) post.ket) = rs)
    (hrow : ∀ a, BlockAt b de fuel (context a) dim C) (a a' : A) :
    forgetRest dim rs (c_eval C (input a * (input a')ᴴ)) =
      forgetRest dim rs (output a * (output a')ᴴ) := by
  apply marginal_pair_of_pure_family C rs input output ?_ a a'
  intro x
  have hp := hrow x (input x * (input x)ᴴ) (by
    simp only [AssertionHolds, postHolds, hA, hpk, satisfiesKetStab, hin])
  simpa only [AssertionHolds, postHolds, hE, hqk, satisfiesKetStab, hout, hrest] using hp

#verify_clean outer_polarization
#verify_clean linear_pair_of_pure_family
#verify_clean marginal_pair_of_pure_family
#verify_clean BlockAt.pair_of_linear_kets

end FormalRV.QParamSpec.Hoare
