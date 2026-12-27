import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopChain

/-!
# Top-level chain: label and frame lemmas

This module supplies the label lemmas the composition of the top's six statements on the branch
invariant reads (see `TopChain`). The label `L2` after the approximate modexp reads zero below the
exponent, on the discrete-log band and above `top` (`L2_low`, `L2_dlog`, `L2_high`); the measured stage
leaves the low wires, the high wires and the discrete-log band alone (`mz_off_low`, `mz_off_high`,
`mz_off_dlog`); and the three frame changes collapse (`frames_collapse`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named)
open ApproxFramed (arow aFuel)

section labels
variable (T : Tables) (u : String → Nat) (N : TopNum u)
include N

theorem L2_low (y e q : Nat) (hq : q < u "expBase") : L2 u y e q = false := by
  have := N.expDlog; have := N.dlogAcc
  unfold L2; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the discrete-log band reads zero after the approximate modexp (the gradient's home) -/
theorem L2_dlog (y e q : Nat) (h1 : u "dlogBase" ≤ q) (h2 : q < u "dlogBase" + 3 * (u "D" + 2)) :
    L2 u y e q = false := by
  have := N.expDlog; have := N.dlogAcc
  unfold L2; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem L2_high (y e q : Nat) (hq : u "top" ≤ q) : L2 u y e q = false := by
  have := N.accRes; have := res_top u N; have := N.expDlog; have := N.dlogAcc
  unfold L2; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem mz_off_high (q : Nat) (hq : mzB u + (u "f" + 1) ≤ q) (hqd : q < u "dim") (x : Nat × Nat) :
    L3 T u x q = L2 u x.1 (eA T u x) q := by
  have := N.accRes; have := res_top u N
  have : u "top" ≤ mzB u := Nat.le_add_right _ _
  unfold L3
  refine mzOut_off (vM u) _ q (by simpa [vM] using! hqd) (fun k hk ↦ ?_)
  simp only [vM] at hk ⊢; simp at hk ⊢
  constructor <;> omega

theorem mz_off_low (q : Nat) (hq : q < u "expBase") (hqd : q < u "dim") (x : Nat × Nat) :
    L3 T u x q = L2 u x.1 (eA T u x) q := by
  have := N.expDlog; have := N.dlogAcc; have := res_top u N; have := N.accRes
  unfold L3
  refine mzOut_off (vM u) _ q (by simpa [vM] using! hqd) (fun k hk ↦ ?_)
  simp only [vM, mzB] at hk ⊢; simp at hk ⊢
  constructor <;> omega

/-- the measured stage leaves the discrete-log band alone -/
theorem mz_off_dlog (q : Nat) (h1 : u "dlogBase" ≤ q) (h2 : q < u "dlogBase" + 3 * (u "D" + 2))
    (hqd : q < u "dim") (x : Nat × Nat) : L3 T u x q = L2 u x.1 (eA T u x) q := by
  have := N.expDlog; have := N.dlogAcc; have := res_top u N; have := N.accRes
  unfold L3
  refine mzOut_off (vM u) _ q (by simpa [vM] using! hqd) (fun k hk ↦ ?_)
  simp only [vM, mzB] at hk ⊢; simp at hk ⊢
  constructor <;> omega

end labels

end FormalRV.Audit.Gidney2025.TopFramed

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named)
open ApproxFramed (arow aFuel)

/-- the three frame changes collapse: the readout states in the frame are the frame of the
states the commands produce -/
theorem frames_collapse (dim A g : Nat) (hfit : ∀ i, i < g → A + 1 + 3 * i < dim)
    (CP C1 C2 : BaseCom dim) (ρ : DensityMat dim) :
    frameL dim A g C2 (frameL dim A g C1 (frameP dim A g CP ρ)) =
      (gU dim A g)ᴴ * c_eval C2 (c_eval C1 (c_eval CP ρ)) * gU dim A g := by
  obtain ⟨-, hUU'⟩ := gU_unitary dim A g hfit
  rw [frameL_apply, frameL_apply, frameP_apply]
  have e (X : DensityMat dim) :
      gU dim A g * ((gU dim A g)ᴴ * X * gU dim A g) * (gU dim A g)ᴴ = X := by
    simp only [← Matrix.mul_assoc]
    rw [hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
  rw [e, e]

end FormalRV.Audit.Gidney2025.TopFramed
