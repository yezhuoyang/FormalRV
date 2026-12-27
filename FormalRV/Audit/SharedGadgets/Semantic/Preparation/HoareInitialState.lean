import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Hoare.Semantic

/-!
# The top-level all-zero assertion determines the input density: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState` that read no
program: `normalized_zero_support`. Gidney2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareInitialState

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1 (zeroKet)

private theorem zero_projector (dim : Nat) :
    bandProj dim (List.range dim) (fun _ ↦ false) =
      Matrix.single (0 : Fin (2 ^ dim)) 0 (1 : ℂ) := by
  rw [bandProj_eq_diagonal dim (List.range dim) (fun _ ↦ false)
    (fun _ h ↦ List.mem_range.mp h)]
  have hpattern (i : Fin (2 ^ dim)) :
      (∀ p ∈ (List.range dim).zipIdx, nat_to_funbool dim i.val p.1 = false) ↔ i = 0 := by
    have hread :
        (∀ p ∈ (List.range dim).zipIdx, nat_to_funbool dim i.val p.1 = false) ↔
          ∀ j, j < dim → nat_to_funbool dim i.val j = false := by
      simpa using! window_pattern_iff 0 dim (nat_to_funbool dim i.val) 0
    rw [hread]
    constructor
    · intro h
      apply Fin.ext
      have he := funbool_to_nat_congr dim (nat_to_funbool dim i.val) (fun _ ↦ false) h
      simpa only [funbool_to_nat_nat_to_funbool dim i.val i.isLt,
        funbool_to_nat_const_false, Fin.val_zero] using! he
    · intro hi
      subst i
      simp [nat_to_funbool]
  have hdiag :
      (fun i : Fin (2 ^ dim) ↦
        if ∀ p ∈ (List.range dim).zipIdx, nat_to_funbool dim i.val p.1 = false
        then (1 : ℂ) else 0) = fun i ↦ if i = 0 then 1 else 0 := by
    funext i
    simp only [hpattern i]
  rw [hdiag]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.single_apply]
  grind only

private theorem zero_density (dim : Nat) :
    zeroKet dim * (zeroKet dim).conjTranspose =
      Matrix.single (0 : Fin (2 ^ dim)) 0 (1 : ℂ) := by
  have hv : zeroKet dim = Matrix.single (0 : Fin (2 ^ dim)) (0 : Fin 1) (1 : ℂ) := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [zeroKet, f_to_vec_apply, funbool_to_nat_const_false,
      Matrix.single_apply, Fin.ext_iff, Fin.val_zero, and_true, eq_comm]
  rw [hv, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]

/-- Full-band zero support and unit trace determine the actual zero density.
Positivity is already part of the caller's `ValidState` and is not redefined here. -/
theorem normalized_zero_support (dim : Nat) (ρ : DensityMat dim)
    (htrace : Matrix.trace ρ = 1)
    (hsupport : bandProj dim (List.range dim) (fun _ ↦ false) * ρ *
      (bandProj dim (List.range dim) (fun _ ↦ false)).conjTranspose = ρ) :
    ρ = zeroKet dim * (zeroKet dim).conjTranspose := by
  rw [zero_projector, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_mul_single, one_mul, mul_one] at hsupport
  have h00 := congrArg Matrix.trace hsupport
  rw [Matrix.trace_single_eq_same, htrace] at h00
  rw [h00] at hsupport
  exact hsupport.symm.trans (zero_density dim).symm

end FormalRV.Audit.GidneyEkera2021.HoareInitialState
