import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParam.Ex1_ParallelH

/-!
# The top-level all-zero assertion determines the input density

This module proves that the parsed top-level all-zero `assumes` determines the normalized input density,
through the writer-projector meaning and `ValidState` rather than a separately prepared-state premise.
Full-band zero support and unit trace give the zero density (`zero_projector`, `zero_density`,
`normalized_zero_support`), and the parsed `assumes` row has that shape (`parsed_assumes_shape`,
`parsed_assumes_eq_zero`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareInitialState

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1 (zeroKet)
open ResourceProof (geTopReq)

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
      simpa using window_pattern_iff 0 dim (nat_to_funbool dim i.val) 0
    rw [hread]
    constructor
    · intro h
      apply Fin.ext
      have he := funbool_to_nat_congr dim (nat_to_funbool dim i.val) (fun _ ↦ false) h
      simpa only [funbool_to_nat_nat_to_funbool dim i.val i.isLt,
        funbool_to_nat_const_false, Fin.val_zero] using he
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

/-- Literal shape pin for the actual parsed top-level `assumes` row. -/
theorem parsed_assumes_shape : geTopReq.assumes =
    some ({ ket := .w (.ketConst false (.range .q (.lit 0) (.var "dim"))) } : Assertion) := rfl

/-- Every normalized valid state satisfying the actual full physical-dimension
input assertion is the concrete zero input used by the proved source channel. -/
theorem parsed_assumes_eq_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (h_dim : c.lookupVar "dim" = (dim : ℂ)) (ρ : DensityMat dim)
    (hvalid : ValidState ρ)
    (hassumes : StateAssertionHolds de fuel c dim geTopReq.assumes ρ) :
    ρ = zeroKet dim * (zeroKet dim).conjTranspose := by
  have hquantum := hassumes.1
  rw [parsed_assumes_shape] at hquantum
  change satisfiesWriter de fuel c dim
    (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at hquantum
  have hwires := wires_range_zero de fuel c (.var "dim") dim
    (by simpa only [evalF_var_any] using h_dim)
  change bandProj dim ((Band.range .q (.lit 0) (.var "dim")).wires de fuel c)
      (fun _ ↦ false) * ρ *
    (bandProj dim ((Band.range .q (.lit 0) (.var "dim")).wires de fuel c)
      (fun _ ↦ false)).conjTranspose = ρ at hquantum
  rw [hwires] at hquantum
  exact normalized_zero_support dim ρ hvalid.2 hquantum

#verify_clean normalized_zero_support
#verify_clean parsed_assumes_shape
#verify_clean parsed_assumes_eq_zero

end FormalRV.Audit.GidneyEkera2021.HoareInitialState
