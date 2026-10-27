import FormalRV.QParamPPM.CczTeleport.Ccx.CcxCapsule
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxIdeal
import FormalRV.QParamPPM.CczTeleport.Unitary
import FormalRV.QParamPPM.CczTeleport.Junk

/-!
# Facts about the S-CCX operator and junk

`ccxP_eq`: `H_c CCZ H_c` is the CCZ form with the target's axis `X` (the ideal side's `ccxPad`).
`ccxP_unitary`, `ccxP_within`: it is unitary and acts within its three wires.
`invis_ccxJunk`, `ccxJunk_supp`: the S-CCX junk is invisible to data observables and keeps a
clean outside wire clean, because `H_c` acts on a data wire.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion
open FormalRV.Descent.Passes (Invis)

variable {dim : Nat}

theorem hP_eigP {c : Nat} (hc : c < dim) (P : Square dim) :
    hP dim c * eigP P * hP dim c = eigP (hP dim c * P * hP dim c) := by
  simp only [eigP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hP_sq hc]

theorem hP_eigM {c : Nat} (hc : c < dim) (P : Square dim) :
    hP dim c * eigM P * hP dim c = eigM (hP dim c * P * hP dim c) := by
  simp only [eigM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hP_sq hc]

theorem hP_eproj {c : Nat} (hc : c < dim) (P : Square dim) (b : Bool) :
    hP dim c * eproj P b * hP dim c = eproj (hP dim c * P * hP dim c) b := by
  cases b
  · exact hP_eigP hc P
  · exact hP_eigM hc P

theorem hP_z (c : Fin dim) : hP dim c * pad_u dim c σz * hP dim c = pad_u dim c σx := by
  rw [hP, pad_u_mul_pad_u, pad_u_mul_pad_u, hMatrix_σz_hMatrix']

/-- ★ `H_c CCZ H_c` is `CCX`, the CCZ form with the target's axis `X`. -/
theorem ccxP_eq (a b c : Fin dim) (hac : a ≠ c) (hbc : b ≠ c) :
    ccxP a b c = ccxPad a b c := by
  have nac : (a : Nat) ≠ c := fun e ↦ hac (Fin.ext e)
  have nbc : (b : Nat) ≠ c := fun e ↦ hbc (Fin.ext e)
  have hc := c.isLt
  have ca : ∀ b', hP dim c * eproj (pad_u dim a σz) b' = eproj (pad_u dim a σz) b' * hP dim c :=
    fun b' ↦ by
      cases b'
      · exact ((Within.eigP' (S := [(a : Nat)]) (Within.pad (dim := dim) (by simp) σz)) c
          (by simpa using Ne.symm nac) hMatrix).symm
      · exact ((Within.eigM' (S := [(a : Nat)]) (Within.pad (dim := dim) (by simp) σz)) c
          (by simpa using Ne.symm nac) hMatrix).symm
  have cb : ∀ b', hP dim c * eproj (pad_u dim b σz) b' = eproj (pad_u dim b σz) b' * hP dim c :=
    fun b' ↦ by
      cases b'
      · exact ((Within.eigP' (S := [(b : Nat)]) (Within.pad (dim := dim) (by simp) σz)) c
          (by simpa using Ne.symm nbc) hMatrix).symm
      · exact ((Within.eigM' (S := [(b : Nat)]) (Within.pad (dim := dim) (by simp) σz)) c
          (by simpa using Ne.symm nbc) hMatrix).symm
  simp only [ccxP, cczP, ccxPad, ccz3, diag3, Fintype.sum_bool, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have e3 : ∀ x y w : Bool, hP dim c * E3 (pad_u dim a σz) (pad_u dim b σz) (pad_u dim c σz) x y w *
      hP dim c = E3 (pad_u dim a σz) (pad_u dim b σz) (pad_u dim c σx) x y w := by
    intro x y w
    simp only [E3]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ca x, Matrix.mul_assoc _ (hP dim c), cb y,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (hP dim c), Matrix.mul_assoc, Matrix.mul_assoc,
      hP_eproj hc, hP_z]
    simp only [Matrix.mul_assoc]
  simp only [e3]

/-- ★ `CCX` on three distinct wires is unitary. -/
theorem ccxP_unitary {a b c : Fin dim} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (ccxP a b c)ᴴ * ccxP a b c = 1 := by
  have hc := c.isLt
  have hU := cczP_unitary hab hac hbc
  simp only [ccxP, Matrix.conjTranspose_mul, hP_herm]
  calc hP dim c * ((cczP a b c)ᴴ * hP dim c) * (hP dim c * cczP a b c * hP dim c)
      = hP dim c * ((cczP a b c)ᴴ * (hP dim c * hP dim c) * cczP a b c) * hP dim c := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP_sq hc, Matrix.mul_one, hU, Matrix.mul_one, hP_sq hc]

/-- ★ `CCX` acts within its three wires. -/
theorem ccxP_within (a b c : Fin dim) : Within [(a : Nat), b, c] (ccxP a b c) :=
  Within.mul (Within.mul (Within.pad (by simp) _) (cczP_within a b c)) (Within.pad (by simp) _)

/-- ★ **The S-CCX junk is invisible to data observables**, the target being a data wire. -/
theorem invis_ccxJunk {D : Nat} (c x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (hcD : (c : Nat) < D)
    (h : Invis D (cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃)) :
    Invis D (ccxJunk c x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃) := by
  intro O hO X
  have hc := c.isLt
  have hO' : ∀ w, D ≤ w → CommutesAt (hP dim c * O * hP dim c) w := fun w hw V ↦ by
    have e1 := (pad_commutesAt (dim := dim) (q := (c : Nat)) (r := w) (by omega) hMatrix) V
    have e2 := hO w hw V
    simp only [hP] at e1 ⊢
    simp only [Matrix.mul_assoc]
    rw [e1, ← Matrix.mul_assoc O (pad_u dim w V), e2, Matrix.mul_assoc (pad_u dim w V) O,
      ← Matrix.mul_assoc (pad_u dim c hMatrix) (pad_u dim w V), e1, Matrix.mul_assoc]
  unfold ccxJunk
  simp only [conjBy, hP_herm]
  have k := h (hP dim c * O * hP dim c) hO' (hP dim c * X * hP dim c)
  calc (O * (hP dim c * cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃
          (hP dim c * X * hP dim c) * hP dim c)).trace
      = ((hP dim c * O * hP dim c) * cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃
          (hP dim c * X * hP dim c)).trace := by
        set Y := cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ (hP dim c * X * hP dim c)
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

/-- ★ **The S-CCX junk keeps a clean wire other than the target clean.** -/
theorem ccxJunk_supp (c x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (W₁ W₂ W₃ : List Nat)
    (h₁ : LocalJ W₁ J₁) (h₂ : LocalJ W₂ J₂) (h₃ : LocalJ W₃ J₃) {w : Nat} (hwlt : w < dim)
    (hwc : w ≠ (c : Nat))
    (hw : w ∉ [(x : Nat), y, z, rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃])
    (hw₁ : w ∉ W₁) (hw₂ : w ∉ W₂) (hw₃ : w ∉ W₃) {σ : DensityMat dim}
    (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (ccxJunk c x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ σ) := by
  have hU : hP dim c * BaseUCom.proj w dim false = BaseUCom.proj w dim false * hP dim c :=
    (proj_hP_comm hwc false).symm
  unfold ccxJunk
  exact suppAt_conjBy _ hU (cczJunk_supp x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ W₁ W₂ W₃
    h₁ h₂ h₃ hwlt hw hw₁ hw₂ hw₃ (suppAt_conjBy _ hU hσ))

end FormalRV.QParamPPM.CczTeleport
