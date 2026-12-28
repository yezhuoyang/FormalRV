import FormalRV.QParamPPM.CczTeleport.Auto.AutoCapsule
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcx

/-!
# The S-ACCX template (`|AutoCCZ>` on a whole Toffoli) as a channel

`autoComX` is the reset followed by `autoBodyX`, the template with the target coupled through `X`.
It is `autoCom` seen through `H` on the target (`hrel_autoCom`), so on every input clean on its
records it is `CCX` on `a b c` followed by `autoJunkX` (`auto_ccx_channel`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.Compile.Passes.Fusion

variable {dim : Nat}

section template

variable (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
  (M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
  (Fa Fb Fc : BaseCom dim)

/-- The whole S-ACCX template (target coupled through `X`). -/
noncomputable def autoComX : BaseCom dim :=
  Com.useq (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈)
    (autoBodyX a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂
      zc₁ zc₂ xc₁ xc₂ Fa Fb Fc)

/-- The S-ACCX template's junk: the `|AutoCCZ>` template's, seen through `H` on the target. -/
noncomputable def autoJunkX (σ : DensityMat dim) : DensityMat dim :=
  conjBy (hP dim c) (autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
    m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (conjBy (hP dim c) σ))

end template

/-- **The S-ACCX template is `CCX` followed by junk**, on every input clean on the template's
records and reset records, given the Z-coupled pieces `auto_channel` needs and an X-frame on the
target related to its Z-frame by `H`. -/
theorem auto_ccx_channel (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    (Fa Fb Fc' Fc : BaseCom dim)
    (hD : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (hR : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁,
      zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRlt : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂,
    xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r < dim)
    (hRD : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂,
      zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂],
      r ∉ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3])
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hFfresh : ∀ m ∈ [m₁, m₂, m₃], ComFresh m Fa ∧ ComFresh m Fb ∧ ComFresh m Fc)
    (fFa : ComFresh (c : Nat) Fa) (fFb : ComFresh (c : Nat) Fb) (rFc : HRel c Fc' Fc)
    (ρ : DensityMat dim)
    (hρ : CleanOn dim [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁,
      xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] ρ) :
    c_eval (autoComX a b c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc') ρ =
      autoJunkX c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (conjBy (ccxP a b c) ρ) := by
  have hc := c.isLt
  have nD : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  have hD' := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hD'
  obtain ⟨⟨_, hac, _, _, _, _, _, _, _, _, _⟩, ⟨hbc, _, _, _, _, _, _, _, _, _⟩,
    ⟨hcx, hcy, hcz, hcp1, hcq1, hcp2, hcq2, hcp3, hcq3⟩, _⟩ := hD'
  have hcR : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁,
      xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], (c : Nat) ≠ r := fun r hr e ↦
    hRD r hr (by rw [← e]; simp)
  have hcD : ∀ w ∈ [a, b, x, y, z, p1, q1, p2, q2, p3, q3], (c : Nat) ≠ (w : Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Ne.symm (nD hac), Ne.symm (nD hbc), nD hcx, nD hcy, nD hcz, nD hcp1, nD hcq1, nD hcp2,
      nD hcq2, nD hcp3, nD hcq3⟩
  have hfr : ComFresh (c : Nat) (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ :
      BaseCom dim) :=
    ⟨⟨mzInto_fresh (nD hcx) (hcR rx (by simp)), mzInto_fresh (nD hcy) (hcR ry (by simp)),
        mzInto_fresh (nD hcz) (hcR rz (by simp))⟩,
      ⟨mzInto_fresh (nD hcp1) (hcR r₃ (by simp)), mzInto_fresh (nD hcq1) (hcR r₄ (by simp)),
        mzInto_fresh (nD hcp2) (hcR r₅ (by simp))⟩,
      ⟨mzInto_fresh (nD hcq2) (hcR r₆ (by simp)), mzInto_fresh (nD hcp3) (hcR r₇ (by simp)),
        mzInto_fresh (nD hcq3) (hcR r₈ (by simp))⟩⟩
  have hrel : HRel c (autoComX a b c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ M m₁ m₂ m₃
      s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc')
      (autoCom a b c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc) := by
    unfold autoComX autoCom
    exact HRel.useq hc (HRel.fresh hc _ hfr)
      (hrel_autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂
        xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc' Fc hcD
        (fun r hr ↦ hcR r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            simp [h]))
        fFa fFb rFc)
  rw [hrel ρ]
  have hρ' : CleanOn dim [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂,
      xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] (conjBy (hP dim c) ρ) := fun w hw ↦
    suppAt_conjBy _ (pad_u_disjoint_comm' dim c w _ _ (hcR w hw)) (hρ w hw)
  rw [auto_channel a b c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ M m₁ m₂ m₃ s₁ s₂ s₃
    za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc hD hR hRlt hRD hFa hFb hFc
    hFfresh _ hρ']
  unfold autoJunkX
  refine congrArg (conjBy (hP dim c))
    (congrArg (autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
      m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂) ?_)
  simp only [ccxP, ← conjBy_mul]
  refine congrArg (fun M ↦ conjBy M ρ) ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_sq hc, Matrix.one_mul]

end FormalRV.QParamPPM.CczTeleport
