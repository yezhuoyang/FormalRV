import FormalRV.QParamPPM.CczTeleport.Auto.AutoBody
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxCapsule

/-!
# The Toffoli through one `|AutoCCZ>`: the template conjugated by `H` on the target

`autoBodyX` is the S-ACCX template after its reset in its Toffoli form (OCaml `Ppmc.auto_ccx`,
R1 `lower_autoccz ~toffoli:true`): the target `c` couples through `M(X_c Z_z)` (`measComX`) and
every frame on the target is an `X_c` frame; everything else is `autoBody`.  `hrel_autoBody`: it
is `autoBody` conjugated by `H` on `c`.  `auto_bodyX`: on a state clean on its sites and records it
is the `H_c`-conjugate of `auto_body`'s branch sum.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-- The S-ACCX template after its reset, Toffoli form: `autoBody` with the target read in `X`
in its surgery and `Fc` an `X_c` frame. -/
noncomputable def autoBodyX (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim) : BaseCom dim :=
  Com.useq (autoPrepCom x y z p1 q1 p2 q2 p3 q3)
    (Com.useq (measComX a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃)
      (Com.useq
        (pairsCom a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂
          Fa Fb Fc)
        (Com.useq (Com.meas s₁ Fa Com.cskip) (Com.useq (Com.meas s₂ Fb Com.cskip)
          (Com.meas s₃ Fc Com.cskip)))))

/-! ## The routing pairs are related piecewise -/

theorem hrel_zBlock {t : Nat} (ht : t < dim) (M : Nat) (p q : Fin dim) (z1 z2 pu pv : Nat)
    {Fu' Fu Fv' Fv : BaseCom dim} (hp : t ≠ p) (hq : t ≠ q) (hM : t ≠ M) (h1 : t ≠ z1)
    (h2 : t ≠ z2) (hu : t ≠ pu) (hv : t ≠ pv) (rFu : HRel t Fu' Fu) (rFv : HRel t Fv' Fv) :
    HRel t (zBlock M p q z1 z2 pu pv Fu' Fv') (zBlock M p q z1 z2 pu pv Fu Fv) := by
  unfold zBlock
  exact HRel.useq ht (HRel.fresh ht _ (fresh_meas1 t M z1 p .z hp hM h1))
    (HRel.useq ht (HRel.fresh ht _ (fresh_meas1 t M z2 q .z hq hM h2))
      (HRel.useq ht (HRel.meas ht (Ne.symm h2) rFu) (HRel.useq ht (HRel.meas ht (Ne.symm hv) rFu)
        (HRel.useq ht (HRel.meas ht (Ne.symm h1) rFv) (HRel.meas ht (Ne.symm hu) rFv)))))

theorem hrel_xBlock {t : Nat} (ht : t < dim) (M : Nat) (p q : Fin dim) (x1 x2 : Nat)
    {Fu' Fu Fv' Fv : BaseCom dim} (hp : t ≠ p) (hq : t ≠ q) (hM : t ≠ M) (h1 : t ≠ x1)
    (h2 : t ≠ x2) (rFu : HRel t Fu' Fu) (rFv : HRel t Fv' Fv) :
    HRel t (xBlock M p q x1 x2 Fu' Fv') (xBlock M p q x1 x2 Fu Fv) := by
  unfold xBlock
  exact HRel.useq ht (HRel.fresh ht _ (fresh_meas1 t M x1 p .x hp hM h1))
    (HRel.useq ht (HRel.fresh ht _ (fresh_meas1 t M x2 q .x hq hM h2))
      (HRel.useq ht (HRel.meas ht (Ne.symm h1) rFu) (HRel.meas ht (Ne.symm h2) rFv)))

theorem hrel_condNot {t : Nat} (ht : t < dim) (m : Nat) (hm : t ≠ m) {Q' Q : BaseCom dim}
    (hQ : HRel t Q' Q) : HRel t (condNotCom m Q') (condNotCom m Q) := by
  unfold condNotCom
  have hX : HRel t (Com.embedU (BaseUCom.X m) : BaseCom dim) (Com.embedU (BaseUCom.X m)) :=
    HRel.fresh ht _ (by simp [ComFresh, BaseUCom.is_fresh, BaseUCom.X, hm])
  exact HRel.useq ht hX (HRel.useq ht (HRel.meas ht (Ne.symm hm) hQ) hX)

theorem hrel_pairCom {t : Nat} (ht : t < dim) (M m : Nat) (p q : Fin dim)
    (z1 z2 x1 x2 pu pv : Nat) {Fu' Fu Fv' Fv : BaseCom dim} (hp : t ≠ p) (hq : t ≠ q)
    (hM : t ≠ M) (hm : t ≠ m) (hz1 : t ≠ z1) (hz2 : t ≠ z2) (hx1 : t ≠ x1) (hx2 : t ≠ x2)
    (hu : t ≠ pu) (hv : t ≠ pv) (rFu : HRel t Fu' Fu) (rFv : HRel t Fv' Fv) :
    HRel t (pairCom M m p q z1 z2 x1 x2 pu pv Fu' Fv') (pairCom M m p q z1 z2 x1 x2 pu pv Fu Fv) := by
  unfold pairCom
  exact HRel.useq ht (HRel.meas ht (Ne.symm hm) (hrel_zBlock ht M p q z1 z2 pu pv hp hq hM hz1 hz2
    hu hv rFu rFv)) (hrel_condNot ht m hm (hrel_xBlock ht M p q x1 x2 hp hq hM hx1 hx2 rFu rFv))

/-- ★ The routing pairs and doubly guarded frames, with related frames. -/
theorem hrel_pairsCom {t : Nat} (ht : t < dim) (a b c p1 q1 p2 q2 p3 q3 : Fin dim)
    (M m₁ m₂ m₃ : Nat) (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    {Fa' Fa Fb' Fb Fc' Fc : BaseCom dim}
    (hP : ∀ w ∈ [p1, q1, p2, q2, p3, q3], t ≠ (w : Nat))
    (hR : ∀ r ∈ [M, m₁, m₂, m₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], t ≠ r)
    (rFa : HRel t Fa' Fa) (rFb : HRel t Fb' Fb) (rFc : HRel t Fc' Fc) :
    HRel t (pairsCom a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂
        xc₁ xc₂ Fa' Fb' Fc')
      (pairsCom a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂
        xc₁ xc₂ Fa Fb Fc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP hR
  obtain ⟨hp1, hq1, hp2, hq2, hp3, hq3⟩ := hP
  obtain ⟨hM, hm₁, hm₂, hm₃, hza₁, hza₂, hxa₁, hxa₂, hzb₁, hzb₂, hxb₁, hxb₂, hzc₁, hzc₂, hxc₁,
    hxc₂⟩ := hR
  unfold pairsCom
  exact HRel.useq ht (hrel_pairCom ht M m₁ p1 q1 za₁ za₂ xa₁ xa₂ m₂ m₃ hp1 hq1 hM hm₁ hza₁ hza₂
      hxa₁ hxa₂ hm₂ hm₃ rFb rFc)
    (HRel.useq ht (hrel_pairCom ht M m₂ p2 q2 zb₁ zb₂ xb₁ xb₂ m₁ m₃ hp2 hq2 hM hm₂ hzb₁ hzb₂
      hxb₁ hxb₂ hm₁ hm₃ rFa rFc)
    (HRel.useq ht (hrel_pairCom ht M m₃ p3 q3 zc₁ zc₂ xc₁ xc₂ m₁ m₂ hp3 hq3 hM hm₃ hzc₁ hzc₂
      hxc₁ hxc₂ hm₁ hm₂ rFa rFb)
    (HRel.useq ht (HRel.meas ht (Ne.symm hm₁) (HRel.meas ht (Ne.symm hm₂) rFc))
    (HRel.useq ht (HRel.meas ht (Ne.symm hm₁) (HRel.meas ht (Ne.symm hm₃) rFb))
      (HRel.meas ht (Ne.symm hm₂) (HRel.meas ht (Ne.symm hm₃) rFa))))))

/-- The `|AutoCCZ>` preparation does not touch a wire outside its nine sites. -/
theorem fresh_autoPrep (t : Nat) (x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (h : ∀ w ∈ [x, y, z, p1, q1, p2, q2, p3, q3], t ≠ (w : Nat)) :
    ComFresh t (autoPrepCom x y z p1 q1 p2 q2 p3 q3) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hx, hy, hz, hp1, hq1, hp2, hq2, hp3, hq3⟩ := h
  simp [autoPrepCom, pairGates, prepCom, ComFresh, BaseUCom.is_fresh, BaseUCom.H, BaseUCom.CCX,
    BaseUCom.CNOT, BaseUCom.X, BaseUCom.Rz, BaseUCom.T, BaseUCom.TDAG, hx, hy, hz, hp1, hq1, hp2,
    hq2, hp3, hq3]

/-- The surgeries and readouts with the target read in `X`: the `Z` ones conjugated by `H_c`. -/
theorem hrel_measComX (a b c x y z : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (ca : (c : Nat) ≠ a) (cb : (c : Nat) ≠ b) (cx : (c : Nat) ≠ x) (cy : (c : Nat) ≠ y)
    (cz : (c : Nat) ≠ z) (cM : (c : Nat) ≠ M) (cm₁ : (c : Nat) ≠ m₁) (cm₂ : (c : Nat) ≠ m₂)
    (cs₁ : (c : Nat) ≠ s₁) (cs₂ : (c : Nat) ≠ s₂) (cs₃ : (c : Nat) ≠ s₃) :
    HRel c (measComX a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃) (measCom a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃) := by
  have hc := c.isLt
  have fr := fun C h ↦ HRel.fresh (t := (c : Nat)) hc (C : BaseCom dim) h
  unfold measComX measCom
  exact HRel.useq hc (fr _ (fresh_meas2 _ _ _ _ _ _ _ ca cx cM cm₁))
    (HRel.useq hc (fr _ (fresh_meas2 _ _ _ _ _ _ _ cb cy cM cm₂))
      (HRel.useq hc (hrel_meas_x1 hc M m₃ z)
        (HRel.useq hc (fr _ (fresh_meas1 _ _ _ _ _ cx cM cs₁))
          (HRel.useq hc (fr _ (fresh_meas1 _ _ _ _ _ cy cM cs₂))
            (fr _ (fresh_meas1 _ _ _ _ _ cz cM cs₃))))))

/-! ## The whole body -/

/-- ★★ **The S-ACCX template (Toffoli form) is the `|AutoCCZ>` template conjugated by `H` on the
target**, when the target is none of the other sites and records, the frames on `a`, `b` do not
touch it, and the target frames are related by `H_c` (`hrel_frame` for an `X_c` / `Z_c` pair). -/
theorem hrel_autoBody (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc' Fc : BaseCom dim)
    (hcD : ∀ w ∈ [a, b, x, y, z, p1, q1, p2, q2, p3, q3], (c : Nat) ≠ (w : Nat))
    (hcR : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
      xc₁, xc₂], (c : Nat) ≠ r)
    (hFa : ComFresh (c : Nat) Fa) (hFb : ComFresh (c : Nat) Fb) (rFc : HRel c Fc' Fc) :
    HRel c (autoBodyX a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc')
      (autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc) := by
  have hc := c.isLt
  have hcD' := hcD
  have hcR' := hcR
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcD' hcR'
  obtain ⟨ca, cb, cx, cy, cz, cp1, cq1, cp2, cq2, cp3, cq3⟩ := hcD'
  obtain ⟨cM, cm₁, cm₂, cm₃, cs₁, cs₂, cs₃, cza₁, cza₂, cxa₁, cxa₂, czb₁, czb₂, cxb₁, cxb₂, czc₁,
    czc₂, cxc₁, cxc₂⟩ := hcR'
  have rFa := HRel.fresh hc Fa hFa
  have rFb := HRel.fresh hc Fb hFb
  unfold autoBodyX autoBody
  refine HRel.useq hc (HRel.fresh hc _ (fresh_autoPrep _ x y z p1 q1 p2 q2 p3 q3 ?_))
    (HRel.useq hc (hrel_measComX a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃ ca cb cx cy cz cM cm₁ cm₂ cs₁
      cs₂ cs₃) (HRel.useq hc
      (hrel_pairsCom hc a b c p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂
        xc₁ xc₂ ?_ ?_ rFa rFb rFc)
      (HRel.useq hc (HRel.meas hc (Ne.symm cs₁) rFa)
        (HRel.useq hc (HRel.meas hc (Ne.symm cs₂) rFb) (HRel.meas hc (Ne.symm cs₃) rFc)))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cx, cy, cz, cp1, cq1, cp2, cq2, cp3, cq3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cp1, cq1, cp2, cq2, cp3, cq3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cM, cm₁, cm₂, cm₃, cza₁, cza₂, cxa₁, cxa₂, czb₁, czb₂, cxb₁, cxb₂, czc₁, czc₂, cxc₁,
      cxc₂⟩

/-- ★ The same with the target frames given by their channels: `Fc'` an `X_c` frame and `Fc` a
`Z_c` frame. -/
theorem hrel_autoBody_frames (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc' Fc : BaseCom dim)
    (hcD : ∀ w ∈ [a, b, x, y, z, p1, q1, p2, q2, p3, q3], (c : Nat) ≠ (w : Nat))
    (hcR : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
      xc₁, xc₂], (c : Nat) ≠ r)
    (hFa : ComFresh (c : Nat) Fa) (hFb : ComFresh (c : Nat) Fb)
    (hFc' : ∀ σ, c_eval Fc' σ = conjBy (pad_u dim c σx) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ) :
    HRel c (autoBodyX a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc')
      (autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc) :=
  hrel_autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
    za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc' Fc hcD hcR hFa hFb
    (hrel_frame c.isLt hFc' hFc)

set_option maxHeartbeats 1000000 in
/-- ★★ **The S-ACCX template after its reset, Toffoli form**: on a state clean on its sites and
records it is `auto_body`'s branch sum seen through `H` on the target. -/
theorem auto_bodyX (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc' Fc : BaseCom dim)
    (hD : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (hR : [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRlt : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁,
      xc₂], r < dim)
    (hRD : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁,
      xc₂], r ∉ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3])
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc' : ∀ σ, c_eval Fc' σ = conjBy (pad_u dim c σx) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hFfresh : ∀ m ∈ [m₁, m₂, m₃], ComFresh m Fa ∧ ComFresh m Fb ∧ ComFresh m Fc)
    (fFa : ComFresh (c : Nat) Fa) (fFb : ComFresh (c : Nat) Fb)
    (τ : DensityMat dim)
    (hτS : ∀ w : Fin dim, w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → SuppAt dim w false τ)
    (hτR : CleanOn dim [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
      xc₁, xc₂] τ) :
    c_eval (autoBodyX a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
        za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc') τ =
      conjBy (hP dim c) (∑ i : AIdx, conjBy (autoKI a b c x y z p1 q1 p2 q2 p3 q3 i)
        (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i
          (conjBy (hP dim c) τ))) := by
  have hcL : c ∉ [x, y, z, p1, q1, p2, q2, p3, q3] :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hD).2).2).1
  have hcD : ∀ w ∈ [a, b, x, y, z, p1, q1, p2, q2, p3, q3], (c : Nat) ≠ (w : Nat) := by
    intro w hw e
    have hcw : c = w := Fin.ext e
    subst hcw
    have h1 := (List.nodup_cons.mp hD).1
    have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hD).2).1
    rcases List.mem_cons.mp hw with h | hw
    · subst h; simp at h1
    · rcases List.mem_cons.mp hw with h | hw
      · subst h; simp at h2
      · exact hcL hw
  have hcR : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂,
      xc₁, xc₂], (c : Nat) ≠ r := fun r hr e ↦ hRD r hr (by rw [← e]; simp)
  rw [hrel_autoBody_frames a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
    za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc' Fc hcD hcR fFa fFb hFc' hFc τ]
  have hτS' : ∀ w : Fin dim, w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
      SuppAt dim w false (conjBy (hP dim c) τ) := fun w hw ↦
    suppAt_conjBy _ (pad_u_disjoint_comm' dim c w _ _ (fun e ↦ hcL (by rw [Fin.ext e]; exact hw)))
      (hτS w hw)
  have hτR' : CleanOn dim [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁,
      zc₂, xc₁, xc₂] (conjBy (hP dim c) τ) := fun w hw ↦
    suppAt_conjBy _ (pad_u_disjoint_comm' dim c w _ _ (hcR w hw)) (hτR w hw)
  rw [auto_body a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃
    za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc hD hR hRlt hRD hFa hFb hFc hFfresh
    _ hτS' hτR']

end FormalRV.QParamPPM.CczTeleport
