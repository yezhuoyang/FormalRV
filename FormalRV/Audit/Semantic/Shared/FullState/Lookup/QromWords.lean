import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Examples.Lookup.SegCohGeneric

/-!
# The measure-uncompute cell of a lookup

`hcxhCom` is `CZ(ct, ad)` as `H; CX; H`; `blockComg_eval`: the lowered measure-uncompute cell is the
release cell `relCell` around it; `hcxh_outer` is its action on basis pairs. The shared unary lookup
(`Lookup/UnaryQROM`) and GidneyEkera2021's QROM rows use them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg bodyComg)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open GEWordContract
open Matrix

section UQCells

/-! ### The measure-uncompute cell -/

/-- `CZ(ct, ad)` as the gadget writes it -/
noncomputable def hcxhCom (dim ct ad : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad)) (Com.embedU (BaseUCom.H ad)))

/-- the lowered cell is the release cell around `CZ` -/
theorem blockComg_eval (dim q ct ad r : Nat) (ρ : DensityMat dim) :
    c_eval (blockComg dim q ct ad r) ρ = c_eval (relCell (hcxhCom dim ct ad) q r) ρ := rfl

theorem hcxh_outer {dim ct ad : Nat} (hct : ct < dim) (had : ad < dim) (hne : ct ≠ ad)
    (a b : Nat → Bool) :
    c_eval (hcxhCom dim ct ad) (outerOf dim a b) =
      ((if a ct && a ad then (-1 : ℂ) else 1) * star (if b ct && b ad then (-1 : ℂ) else 1)) •
        outerOf dim a b := by
  have hU : ∀ f : Nat → Bool, uc_eval (BaseUCom.H ad : BaseUCom dim) *
      (uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim) *
        (uc_eval (BaseUCom.H ad : BaseUCom dim) * f_to_vec dim f)) =
      (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec dim f := by
    intro f
    rw [← FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim ct ad hct had hne f]
    show _ = (uc_eval (BaseUCom.H ad : BaseUCom dim) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
      * uc_eval (BaseUCom.H ad : BaseUCom dim)) * f_to_vec dim f
    simp only [Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.H ad)) (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
      (c_eval (Com.embedU (BaseUCom.H ad)) (f_to_vec dim a * (f_to_vec dim b)ᴴ))) = _
  simp only [c_eval_embedU]
  have e : ∀ (M N : Square dim) (u v : Vec dim), M * (N * (M * (u * vᴴ) * Mᴴ) * Nᴴ) * Mᴴ =
      (M * (N * (M * u))) * (M * (N * (M * v)))ᴴ := by
    intro M N u v; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hU a, hU b, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

end UQCells

end GEFullStatePilot
