import FormalRV.QParamPPM.CczTeleport.Capsule
import FormalRV.Descent.Passes.Observable.ObsLeaves

/-!
# The template's junk is invisible to data observables

`cczJunk` acts on the sites, the records and the gadgets' resources only, and keeps trace there
(`invis_cczJunk`): each branch's weight is `1/512`, its ancilla states have norm `8`, and there are
64 branches.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion FormalRV.QParamPPM.CczTeleport
open FormalRV.Descent.Passes (Invis invis_c_eval Invis.comp invis_id)

variable {dim : Nat}

/-! ## Traces against a data observable -/

theorem trace_flip {O : Square dim} {r : Nat} (hr : r < dim) (hO : CommutesAt O r) (b : Bool)
    (Z : DensityMat dim) : (O * flip r b Z).trace = (O * Z).trace := by
  cases b
  · rfl
  · set S := pad_u dim r σx
    have hSS : S * S = 1 := by rw [pad_u_mul_pad_u, σx_mul_σx, σi_eq_one, pad_u_one hr]
    have hSh : Sᴴ = S := by rw [pad_u_conjTranspose, σx_conjTranspose]
    show (O * (S * Z * Sᴴ)).trace = _
    rw [hSh, show O * (S * Z * S) = O * S * Z * S by simp only [Matrix.mul_assoc], hO σx,
      trace_mul_comm (S * O * Z) S, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul]

theorem trace_recs {O : Square dim} {m₁ m₂ m₃ s₁ s₂ s₃ : Nat}
    (hlt : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r < dim)
    (hO : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], CommutesAt O r) (p : Idx) (Z : DensityMat dim) :
    (O * recs m₁ m₂ m₃ s₁ s₂ s₃ p Z).trace = (O * Z).trace := by
  unfold recs
  rw [trace_flip (hlt s₃ (by simp)) (hO s₃ (by simp)), trace_flip (hlt s₂ (by simp)) (hO s₂ (by simp)),
    trace_flip (hlt s₁ (by simp)) (hO s₁ (by simp)), trace_flip (hlt m₃ (by simp)) (hO m₃ (by simp)),
    trace_flip (hlt m₂ (by simp)) (hO m₂ (by simp)), trace_flip (hlt m₁ (by simp)) (hO m₁ (by simp))]

private theorem col_sq (s : ℂ) (hs : s * star s = 1) :
    (FormalRV.Compile.Passes.Fusion.col 1 s)ᴴ * FormalRV.Compile.Passes.Fusion.col 1 s = (2 : ℂ) • proj0 := by
  have hs' : (starRingEnd ℂ) s * s = 1 := by rw [mul_comm]; simpa [Complex.star_def] using hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FormalRV.Compile.Passes.Fusion.col, proj0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    (try rw [hs']) <;> norm_num

/-- One ancilla's readout state, against an observable that commutes on its wire. -/
theorem trace_conj_col {O : Square dim} {w : Nat} (hO : CommutesAt O w) (s : ℂ)
    (hs : s * star s = 1) (W : DensityMat dim) :
    (O * conjBy (pad_u dim w (FormalRV.Compile.Passes.Fusion.col 1 s)) W).trace =
      2 * (O * pad_u dim w proj0 * W).trace := by
  set P := pad_u dim w (FormalRV.Compile.Passes.Fusion.col 1 s)
  have hPP : Pᴴ * P = (2 : ℂ) • pad_u dim w proj0 := by
    rw [pad_u_conjTranspose, pad_u_mul_pad_u, col_sq s hs, pad_u_smul]
  show (O * (P * W * Pᴴ)).trace = _
  rw [show O * (P * W * Pᴴ) = O * P * W * Pᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm (O * P * W) Pᴴ, show Pᴴ * (O * P * W) = Pᴴ * O * P * W by
      simp only [Matrix.mul_assoc]]
  have hc : Pᴴ * O = O * Pᴴ := by
    rw [pad_u_conjTranspose]; exact (hO _).symm
  rw [hc, Matrix.mul_assoc O Pᴴ P, hPP, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-! ## The weights -/

theorem cw_norm (p : Idx) : cw p * star (cw p) = 1 / 512 := by
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) = 1 / 8 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hk : ∀ s m : Bool, kap s m * star (kap s m) = 1 / 4 := by
    intro s m; cases s <;> cases m <;> simp [kap, Complex.star_def] <;> norm_num
  have hs : ∀ b : Bool, (if b then -1 else 1 : ℂ) * star (if b then -1 else 1 : ℂ) = 1 := by
    intro b; cases b <;> simp
  simp only [cw, star_mul']
  calc (if p.ma && p.mb && p.mc then -1 else 1 : ℂ) *
        ((((Real.sqrt 8 : ℝ) : ℂ))⁻¹ * (kap p.sx p.ma * kap p.sy p.mb * kap p.sz p.mc)) *
        (star (if p.ma && p.mb && p.mc then -1 else 1 : ℂ) *
          (star (((Real.sqrt 8 : ℝ) : ℂ))⁻¹ *
            (star (kap p.sx p.ma) * star (kap p.sy p.mb) * star (kap p.sz p.mc))))
      = ((if p.ma && p.mb && p.mc then -1 else 1 : ℂ) *
          star (if p.ma && p.mb && p.mc then -1 else 1 : ℂ)) *
        ((((Real.sqrt 8 : ℝ) : ℂ))⁻¹ * star (((Real.sqrt 8 : ℝ) : ℂ))⁻¹) *
        (kap p.sx p.ma * star (kap p.sx p.ma)) * (kap p.sy p.mb * star (kap p.sy p.mb)) *
        (kap p.sz p.mc * star (kap p.sz p.mc)) := by
          rw [star_inv₀]; ring
    _ = 1 / 512 := by rw [hs, h8, hk, hk, hk]; norm_num

/-! ## The reset lands the sites in `|0⟩` on every input -/

theorem suppAt_proj_self {k : Nat} (b : Bool) (σ : DensityMat dim) :
    SuppAt dim k b (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b) := by
  show BaseUCom.proj k dim b * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b) *
    BaseUCom.proj k dim b = _
  rw [show BaseUCom.proj k dim b * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b) *
      BaseUCom.proj k dim b = (BaseUCom.proj k dim b * BaseUCom.proj k dim b) * σ *
      (BaseUCom.proj k dim b * BaseUCom.proj k dim b) by simp only [Matrix.mul_assoc],
    BaseUCom.proj_mul_proj]

theorem cleanOne_lands {r : Nat} (hr : r < dim) (σ : DensityMat dim) :
    SuppAt dim r false
      (c_eval (Com.meas r (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) σ) := by
  rw [c_eval_meas_X]
  exact suppAt_add (suppAt_flip (b := true) hr (suppAt_proj_self true σ))
    (suppAt_proj_self false σ)

theorem cleanCom_lands {rx ry rz : Nat} (hx : rx < dim) (hy : ry < dim) (hz : rz < dim)
    (hxy : rx ≠ ry) (hxz : rx ≠ rz) (hyz : ry ≠ rz) (σ : DensityMat dim) :
    SuppAt dim rx false (c_eval (cleanCom rx ry rz) σ) ∧
      SuppAt dim ry false (c_eval (cleanCom rx ry rz) σ) ∧
      SuppAt dim rz false (c_eval (cleanCom rx ry rz) σ) := by
  have fr : ∀ {w r : Nat}, w ≠ r → ComFresh w
      (Com.meas r (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) := by
    intro w r h
    simp only [ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
    exact ⟨h, h⟩
  simp only [cleanCom, c_eval_useq_rw]
  refine ⟨?_, ?_, cleanOne_lands hz _⟩
  · exact suppAt_c_eval_of_fresh hx _ (fr hxz) (suppAt_c_eval_of_fresh hx _ (fr hxy)
      (cleanOne_lands hx σ))
  · exact suppAt_c_eval_of_fresh hy _ (fr hyz) (cleanOne_lands hy _)

/-! ## Invisibility -/

theorem invis_G₃ {D : Nat} {J₁ J₂ J₃ : DensityMat dim → DensityMat dim} (h₁ : Invis D J₁)
    (h₂ : Invis D J₂) (h₃ : Invis D J₃) (p : Idx) : Invis D (G₃ J₁ J₂ J₃ p) := by
  have g1 : Invis D (G₁ J₁ p) := by
    unfold G₁; split
    · exact h₁.comp invis_id
    · exact invis_id
  have g2 : Invis D (G₂ J₁ J₂ p) := by
    unfold G₂; split
    · exact h₂.comp g1
    · exact g1
  unfold G₃; split
  · exact h₃.comp g2
  · exact g2

theorem comOK_mzInto {A rr : Nat} (hA : A < dim) (hr : rr < dim) :
    FormalRV.Shor.ProgramAdapters.BaseComCPTP.ComOK (mzIntoComC dim A rr) :=
  .useq (.meas hA (.embedU (UCom.WellTyped.app1 hr)) .cskip)
    (.meas hr (.embedU (UCom.WellTyped.app1 hA)) .cskip)

theorem comOK_clean1 {r : Nat} (hr : r < dim) :
    FormalRV.Shor.ProgramAdapters.BaseComCPTP.ComOK
      (Com.meas r (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) :=
  .meas hr (.embedU (UCom.WellTyped.app1 hr)) .cskip

/-- ★ **The template's junk is invisible to data observables.** -/
theorem invis_cczJunk {D : Nat} (x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim)
    (h₁ : Invis D J₁) (h₂ : Invis D J₂) (h₃ : Invis D J₃)
    (hxyz : ∀ q : Fin dim, q ∈ [x, y, z] → D ≤ q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hR : ∀ r ∈ [rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃], D ≤ r ∧ r < dim)
    (hRxyz : ∀ r ∈ [rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃], r ≠ x ∧ r ≠ y ∧ r ≠ z)
    (hr : rx ≠ ry ∧ rx ≠ rz ∧ ry ≠ rz) :
    Invis D (cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃) := by
  intro O hO X
  have hlt : ∀ r ∈ [rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃], r < dim := fun r h ↦ (hR r h).2
  have hD : ∀ r ∈ [rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃], D ≤ r := fun r h ↦ (hR r h).1
  have hrx := hlt rx (by simp)
  have hry := hlt ry (by simp)
  have hrz := hlt rz (by simp)
  obtain ⟨xx, xy, xz⟩ := hRxyz rx (by simp)
  obtain ⟨yx, yy, yz⟩ := hRxyz ry (by simp)
  obtain ⟨zx, zy, zz⟩ := hRxyz rz (by simp)
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  -- the reset after the clean, on any input
  set Y := c_eval (resetCom x y z rx ry rz) (c_eval (cleanCom rx ry rz) X) with hYdef
  have hfresh : ∀ w, w < D → ComFresh w (resetCom x y z rx ry rz : BaseCom dim) ∧
      ComFresh w (cleanCom rx ry rz : BaseCom dim) := by
    intro w hw
    have h1 := hxyz x (by simp); have h2 := hxyz y (by simp); have h3 := hxyz z (by simp)
    have h4 := hD rx (by simp); have h5 := hD ry (by simp); have h6 := hD rz (by simp)
    simp only [resetCom, cleanCom, mzIntoComC, ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
    omega
  have hY : (O * Y).trace = (O * X).trace := by
    have i1 : Invis D (c_eval (resetCom x y z rx ry rz) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (.useq (comOK_mzInto x.isLt hrx) (.useq (comOK_mzInto y.isLt hry)
        (comOK_mzInto z.isLt hrz))) (fun w hw ↦ (hfresh w hw).1)
    have i2 : Invis D (c_eval (cleanCom rx ry rz) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (.useq (comOK_clean1 hrx) (.useq (comOK_clean1 hry) (comOK_clean1 hrz)))
        (fun w hw ↦ (hfresh w hw).2)
    exact (i1.comp i2) O hO X
  have hcl := cleanCom_lands hrx hry hrz hr.1 hr.2.1 hr.2.2 X
  have hYx : SuppAt dim x false Y ∧ SuppAt dim y false Y ∧ SuppAt dim z false Y := by
    simp only [hYdef, resetCom, c_eval_useq_rw]
    refine ⟨?_, ?_, ?_⟩
    · exact suppAt_c_eval_of_fresh x.isLt _ (mzInto_fresh (nx hxz) (Ne.symm zx))
        (suppAt_c_eval_of_fresh x.isLt _ (mzInto_fresh (nx hxy) (Ne.symm yx))
          (mzInto_lands_clean dim x rx x.isLt hrx (Ne.symm xx) _ hcl.1))
    · exact suppAt_c_eval_of_fresh y.isLt _ (mzInto_fresh (nx hyz) (Ne.symm zy))
        (mzInto_lands_clean dim y ry y.isLt hry (Ne.symm yy) _
          (suppAt_c_eval_of_fresh hry _ (mzInto_fresh yx hr.1.symm) hcl.2.1))
    · exact mzInto_lands_clean dim z rz z.isLt hrz (Ne.symm zz) _
        (suppAt_c_eval_of_fresh hrz _ (mzInto_fresh zy hr.2.2.symm)
          (suppAt_c_eval_of_fresh hrz _ (mzInto_fresh zx hr.2.1.symm) hcl.2.2))
  -- one branch
  have hrec : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r < dim ∧ D ≤ r ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z := by
    intro r hm
    have hm' : r ∈ [rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃] :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    exact ⟨hlt r hm', hD r hm', hRxyz r hm'⟩
  have one : ∀ p : Idx, (O * G₃ J₁ J₂ J₃ p ((cw p * star (cw p)) • conjBy (ancP x y z p)
      (recs m₁ m₂ m₃ s₁ s₂ s₃ p Y))).trace = (1 / 64 : ℂ) * (O * X).trace := by
    intro p
    rw [invis_G₃ h₁ h₂ h₃ p O hO, Matrix.mul_smul, trace_smul, smul_eq_mul, cw_norm]
    set W := recs m₁ m₂ m₃ s₁ s₂ s₃ p Y
    have hWx : SuppAt dim x false W ∧ SuppAt dim y false W ∧ SuppAt dim z false W := by
      have nr : ∀ (q : Fin dim), (q : Nat) ∉ [m₁, m₂, m₃, s₁, s₂, s₃] →
          SuppAt dim q false Y → SuppAt dim q false W := fun q hq h ↦ recs_other hq p false h
      have nq : ∀ (q : Fin dim), q ∈ [x, y, z] → (q : Nat) ∉ [m₁, m₂, m₃, s₁, s₂, s₃] := by
        intro q hq hm
        obtain ⟨-, -, a1, a2, a3⟩ := hrec q hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h <;> rw [h] at a1 a2 a3
        · exact a1 rfl
        · exact a2 rfl
        · exact a3 rfl
      exact ⟨nr x (nq x (by simp)) hYx.1, nr y (nq y (by simp)) hYx.2.1,
        nr z (nq z (by simp)) hYx.2.2⟩
    have hs : ∀ b : Bool, (if b then (-1 : ℂ) else 1) * star (if b then (-1 : ℂ) else 1) = 1 := by
      intro b; cases b <;> simp
    have cxy : CommutesAt (O * pad_u dim x proj0) y :=
      CommutesAt.mul (hO y (hxyz y (by simp))) (pad_commutesAt (nx hxy) _)
    have cxz : CommutesAt (O * pad_u dim x proj0 * pad_u dim y proj0) z :=
      CommutesAt.mul (CommutesAt.mul (hO z (hxyz z (by simp))) (pad_commutesAt (nx hxz) _))
        (pad_commutesAt (nx hyz) _)
    have hanc : (O * conjBy (ancP x y z p) W).trace =
        8 * (O * pad_u dim x proj0 * pad_u dim y proj0 * pad_u dim z proj0 * W).trace := by
      unfold ancP
      rw [conjBy_mul, conjBy_mul, trace_conj_col (hO x (hxyz x (by simp))) _ (hs p.sx),
        show O * pad_u dim x proj0 * conjBy (pad_u dim y (FormalRV.Compile.Passes.Fusion.col 1 (if p.sy then -1 else 1)))
          (conjBy (pad_u dim z (FormalRV.Compile.Passes.Fusion.col 1 (if p.sz then -1 else 1))) W) =
          (O * pad_u dim x proj0) * conjBy (pad_u dim y (FormalRV.Compile.Passes.Fusion.col 1 (if p.sy then -1 else 1)))
          (conjBy (pad_u dim z (FormalRV.Compile.Passes.Fusion.col 1 (if p.sz then -1 else 1))) W) from rfl,
        trace_conj_col cxy _ (hs p.sy), trace_conj_col cxz _ (hs p.sz)]
      ring
    have hkill : O * pad_u dim x proj0 * pad_u dim y proj0 * pad_u dim z proj0 * W = O * W := by
      have k : ∀ (q : Nat) (V : DensityMat dim), SuppAt dim q false V →
          pad_u dim q proj0 * V = V := by
        intro q V hV
        conv_lhs => rw [← suppAt_keep hV]
        show BaseUCom.proj q dim false * (BaseUCom.proj q dim false * V *
          BaseUCom.proj q dim false) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, suppAt_keep hV]
      rw [Matrix.mul_assoc (O * pad_u dim x proj0 * pad_u dim y proj0), k z W hWx.2.2,
        Matrix.mul_assoc (O * pad_u dim x proj0), k y W hWx.2.1, Matrix.mul_assoc,
        k x W hWx.1]
    have hrecs : (O * W).trace = (O * Y).trace :=
      trace_recs (fun r h ↦ (hrec r h).1) (fun r h ↦ hO r (hrec r h).2.1) p Y
    rw [hanc, hkill, hrecs, hY]
    ring
  unfold cczJunk
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [← hYdef]
  rw [Finset.sum_congr rfl fun p _ ↦ one p, Finset.sum_const, Finset.card_univ]
  simp only [Idx, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end FormalRV.QParamPPM.CczTeleport
