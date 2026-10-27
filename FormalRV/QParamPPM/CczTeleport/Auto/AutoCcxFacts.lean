import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcxCapsule
import FormalRV.QParamPPM.CczTeleport.Auto.AutoInvis
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxFacts

/-!
# The S-ACCX junk: invisible, and local

Junk seen through `H` on a data wire is invisible when the junk is (`invis_hconj`), and keeps
clean every clean wire other than that one that the junk keeps clean (`supp_hconj`); the S-ACCX
instances are `invis_autoJunkX` and `autoJunkX_supp`.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Descent.Passes (Invis)

variable {dim : Nat}

/-- ★ **Junk seen through `H` on a data wire is invisible** when the junk is. -/
theorem invis_hconj {D : Nat} (c : Fin dim) (J : DensityMat dim → DensityMat dim)
    (hcD : (c : Nat) < D) (h : Invis D J) :
    Invis D (fun σ ↦ conjBy (hP dim c) (J (conjBy (hP dim c) σ))) := by
  intro O hO X
  have hc := c.isLt
  have hO' : ∀ w, D ≤ w → CommutesAt (hP dim c * O * hP dim c) w := fun w hw V ↦ by
    have e1 := (pad_commutesAt (dim := dim) (q := (c : Nat)) (r := w) (by omega) hMatrix) V
    have e2 := hO w hw V
    simp only [hP] at e1 ⊢
    simp only [Matrix.mul_assoc]
    rw [e1, ← Matrix.mul_assoc O (pad_u dim w V), e2, Matrix.mul_assoc (pad_u dim w V) O,
      ← Matrix.mul_assoc (pad_u dim c hMatrix) (pad_u dim w V), e1, Matrix.mul_assoc]
  simp only [conjBy, hP_herm]
  have k := h (hP dim c * O * hP dim c) hO' (hP dim c * X * hP dim c)
  calc (O * (hP dim c * J (hP dim c * X * hP dim c) * hP dim c)).trace
      = ((hP dim c * O * hP dim c) * J (hP dim c * X * hP dim c)).trace := by
        set Y := J (hP dim c * X * hP dim c)
        rw [Matrix.trace_mul_comm O, Matrix.trace_mul_comm (hP dim c * O * hP dim c) Y]
        rw [show hP dim c * Y * hP dim c * O = hP dim c * (Y * hP dim c * O) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (hP dim c)]
        simp only [Matrix.mul_assoc]
    _ = ((hP dim c * O * hP dim c) * (hP dim c * X * hP dim c)).trace := k
    _ = (O * X).trace := by
        have e : hP dim c * O * hP dim c * (hP dim c * X * hP dim c) =
            hP dim c * (O * X) * hP dim c := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (hP dim c * O) (hP dim c) (hP dim c), hP_sq hc, Matrix.mul_one]
        rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_sq hc, Matrix.one_mul]

/-- ★ Junk seen through `H` on `c` keeps clean a clean wire other than `c` that the junk does. -/
theorem supp_hconj (c : Fin dim) (J : DensityMat dim → DensityMat dim) {w : Nat}
    (hwc : w ≠ (c : Nat))
    (hJ : ∀ σ : DensityMat dim, SuppAt dim w false σ → SuppAt dim w false (J σ))
    {σ : DensityMat dim} (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (conjBy (hP dim c) (J (conjBy (hP dim c) σ))) := by
  have hU : hP dim c * BaseUCom.proj w dim false = BaseUCom.proj w dim false * hP dim c :=
    (proj_hP_comm hwc false).symm
  exact suppAt_conjBy _ hU (hJ _ (suppAt_conjBy _ hU hσ))

/-- ★ **The S-ACCX junk is invisible to data observables**, the target being a data wire. -/
theorem invis_autoJunkX {D : Nat} (c x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    (hcD : (c : Nat) < D)
    (h : Invis D (autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
      m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂)) :
    Invis D (autoJunkX c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
      m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂) :=
  invis_hconj c _ hcD h

/-- ★ **The S-ACCX junk keeps a clean wire outside its sites, records and target clean.** -/
theorem autoJunkX_supp (c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    {w : Nat} (hwlt : w < dim) (hwc : w ≠ (c : Nat))
    (hw : w ∉ [(x : Nat), (y : Nat), (z : Nat), (p1 : Nat), (q1 : Nat), (p2 : Nat), (q2 : Nat), (p3 : Nat),
      (q3 : Nat), rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈,
      m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂])
    {σ : DensityMat dim} (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (autoJunkX c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
      m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ σ) :=
  supp_hconj c _ hwc (fun _ h ↦ autoJunk_supp x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
    m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ hwlt hw h) hσ

end FormalRV.QParamPPM.CczTeleport
