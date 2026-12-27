import FormalRV.QParamPPM.CczTeleport.HQuarter
import FormalRV.QParamPPM.CczTeleport.Block2

/-!
# The Toffoli through one `|CCZ>`: its channel

`ccxCom` is the S-CCX template as commands: the `|CCZ>` template with the target `c` coupled
through `M(X_c Z_z)`, its frames `X_c`, and its fix-ups the H-conjugates of the CZ blocks.  It is
`cczCom` conjugated by `H` on `c` (`hrel_ccx`), so on admitted inputs it is `H_c CCZ H_c = CCX`
on the data followed by the same junk as the `|CCZ>` template (`ccx_channel`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-- A two-factor recorded measurement does not touch another wire. -/
theorem fresh_meas2 (t M r q₁ q₂ : Nat) (k₁ k₂ : PKind) (h₁ : t ≠ q₁) (h₂ : t ≠ q₂)
    (hM : t ≠ M) (hr : t ≠ r) : ComFresh t (measurementCom dim M r [⟨q₁, k₁⟩, ⟨q₂, k₂⟩]) := by
  have a1 := fresh_pre (dim := dim) t q₁ k₁ h₁
  have a2 := fresh_pre (dim := dim) t q₂ k₂ h₂
  have b1 := fresh_post (dim := dim) t q₁ k₁ h₁
  have b2 := fresh_post (dim := dim) t q₂ k₂ h₂
  simp only [measurementCom, basisPreCom, basisPostCom, recordedParityCom, ladderCom, List.foldl,
    List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    ComFresh] at a1 a2 b1 b2 ⊢
  simp [BaseUCom.is_fresh, BaseUCom.CNOT, BaseUCom.X, h₁, h₂, hM, hr, a1, a2, b1, b2]

section template

variable (a b c x y z : Fin dim) (rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)

/-- The surgeries and readouts, the target read in X. -/
noncomputable def measComX : BaseCom dim :=
  Com.useq (measurementCom dim M m₁ [⟨a, .z⟩, ⟨x, .z⟩])
    (Com.useq (measurementCom dim M m₂ [⟨b, .z⟩, ⟨y, .z⟩])
      (Com.useq (measurementCom dim M m₃ [⟨c, .x⟩, ⟨z, .z⟩])
        (Com.useq (measurementCom dim M s₁ [⟨x, .x⟩])
          (Com.useq (measurementCom dim M s₂ [⟨y, .x⟩]) (measurementCom dim M s₃ [⟨z, .x⟩])))))

variable (Fa Fb Fc B₁ B₂ B₃ : BaseCom dim)

/-- The S-CCX template as commands. -/
noncomputable def ccxCom : BaseCom dim :=
  Com.useq (resetCom x y z rx ry rz) (Com.useq (prepCom x y z)
    (Com.useq (measComX a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃)
    (Com.useq (Com.useq (Com.meas s₁ Fa Com.cskip) (Com.useq (Com.meas s₂ Fb Com.cskip)
        (Com.meas s₃ Fc Com.cskip)))
      (Com.useq (Com.useq (Com.meas m₁ B₁ Com.cskip) (Com.useq (Com.meas m₂ B₂ Com.cskip)
          (Com.meas m₃ B₃ Com.cskip)))
        (Com.useq (Com.meas m₁ (Com.meas m₂ Fc Com.cskip) Com.cskip)
          (Com.useq (Com.meas m₁ (Com.meas m₃ Fb Com.cskip) Com.cskip)
            (Com.meas m₂ (Com.meas m₃ Fa Com.cskip) Com.cskip)))))))

end template

/-- **The S-CCX template is the `|CCZ>` template conjugated by `H` on the target.** -/
theorem hrel_ccx (a b c x y z : Fin dim) (rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (Fa Fb Fc' Fc B₁' B₁ B₂' B₂ B₃ : BaseCom dim)
    (hcab : (c : Nat) ≠ a ∧ (c : Nat) ≠ b)
    (hcxyz : (c : Nat) ≠ x ∧ (c : Nat) ≠ y ∧ (c : Nat) ≠ z)
    (hcR : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], (c : Nat) ≠ r)
    (hFa : ComFresh (c : Nat) Fa) (hFb : ComFresh (c : Nat) Fb) (hB₃ : ComFresh (c : Nat) B₃)
    (hFc : HRel c Fc' Fc) (hB₁ : HRel c B₁' B₁) (hB₂ : HRel c B₂' B₂) :
    HRel c (ccxCom a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc' B₁' B₂' B₃)
      (cczCom a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc B₁ B₂ B₃) := by
  have hc := c.isLt
  obtain ⟨ca, cb⟩ := hcab
  obtain ⟨cx, cy, cz⟩ := hcxyz
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcR
  obtain ⟨crx, cry, crz, cM, cm₁, cm₂, cm₃, cs₁, cs₂, cs₃⟩ := hcR
  have fr := fun C h ↦ HRel.fresh (t := (c : Nat)) hc (C : BaseCom dim) h
  unfold ccxCom cczCom
  refine HRel.useq hc (fr _ ⟨mzInto_fresh cx crx, mzInto_fresh cy cry, mzInto_fresh cz crz⟩)
    (HRel.useq hc (fr _ ?_) (HRel.useq hc ?_ (HRel.useq hc ?_ (HRel.useq hc ?_ ?_))))
  · simp [prepCom, ComFresh, BaseUCom.is_fresh, BaseUCom.H, BaseUCom.CCX, BaseUCom.CNOT,
      BaseUCom.X, BaseUCom.Rz, BaseUCom.T, BaseUCom.TDAG, cx, cy, cz]
  · unfold measComX measCom
    refine HRel.useq hc (fr _ (fresh_meas2 _ _ _ _ _ _ _ ca cx cM cm₁))
      (HRel.useq hc (fr _ (fresh_meas2 _ _ _ _ _ _ _ cb cy cM cm₂))
        (HRel.useq hc (hrel_meas_x1 hc M m₃ z)
          (HRel.useq hc (fr _ (fresh_meas1 _ _ _ _ _ cx cM cs₁))
            (HRel.useq hc (fr _ (fresh_meas1 _ _ _ _ _ cy cM cs₂))
              (fr _ (fresh_meas1 _ _ _ _ _ cz cM cs₃))))))
  · exact HRel.useq hc (HRel.meas hc (Ne.symm cs₁) (fr _ hFa))
      (HRel.useq hc (HRel.meas hc (Ne.symm cs₂) (fr _ hFb)) (HRel.meas hc (Ne.symm cs₃) hFc))
  · exact HRel.useq hc (HRel.meas hc (Ne.symm cm₁) hB₁)
      (HRel.useq hc (HRel.meas hc (Ne.symm cm₂) hB₂) (HRel.meas hc (Ne.symm cm₃) (fr _ hB₃)))
  · exact HRel.useq hc (HRel.meas hc (Ne.symm cm₁) (HRel.meas hc (Ne.symm cm₂) hFc))
      (HRel.useq hc (HRel.meas hc (Ne.symm cm₁) (HRel.meas hc (Ne.symm cm₃) (fr _ hFb)))
        (HRel.meas hc (Ne.symm cm₂) (HRel.meas hc (Ne.symm cm₃) (fr _ hFa))))

/-- `CCX` on three padded wires: `CCZ` conjugated by `H` on the target. -/
noncomputable abbrev ccxP (a b c : Fin dim) : Square dim := hP dim c * cczP a b c * hP dim c

/-- The S-CCX template's junk: the `|CCZ>` template's, seen through `H` on the target. -/
noncomputable def ccxJunk (c x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (σ : DensityMat dim) : DensityMat dim :=
  conjBy (hP dim c) (cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ (conjBy (hP dim c) σ))

/-- **The S-CCX template is `CCX` followed by junk**, on every input clean on the template's
records, reset records and fix-up resources, given the Z-basis pieces `ccz_channel` needs and
X-basis pieces related to them by `H` on the target. -/
theorem ccx_channel (a b c x y z : Fin dim) (rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (Fa Fb Fc' Fc B₁' B₁ B₂' B₂ B₃ : BaseCom dim) (J₁ J₂ J₃ : DensityMat dim → DensityMat dim)
    (WB₁ WB₂ WB₃ WJ₁ WJ₂ WJ₃ : List Nat)
    (hD : [a, b, c, x, y, z].Nodup)
    (hR : [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃].Nodup)
    (hRlt : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], r < dim)
    (hRD : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], r ∉ [(a : Nat), b, c, x, y, z])
    (hBlt : ∀ w ∈ WB₁ ++ WB₂ ++ WB₃, w < dim)
    (hBD : ∀ w ∈ WB₁ ++ WB₂ ++ WB₃,
      w ∉ [(a : Nat), b, c, x, y, z] ∧ w ∉ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃])
    (hJD : ∀ w ∈ WJ₁ ++ WJ₂ ++ WJ₃,
      w ∉ [(a : Nat), b, c, x, y, z] ∧ w ∉ [M, m₁, m₂, m₃, s₁, s₂, s₃])
    (hW₂ : ∀ w ∈ WB₂, w ∉ WJ₁) (hW₃ : ∀ w ∈ WB₃, w ∉ WJ₁ ++ WJ₂)
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hB₁ : ∀ σ, CleanOn dim (M :: WB₁) σ → c_eval B₁ σ = J₁ (conjBy (czN b c) σ))
    (hB₂ : ∀ σ, CleanOn dim (M :: WB₂) σ → c_eval B₂ σ = J₂ (conjBy (czN a c) σ))
    (hB₃ : ∀ σ, CleanOn dim (M :: WB₃) σ → c_eval B₃ σ = J₃ (conjBy (czN a b) σ))
    (hJ₁ : LocalJ WJ₁ J₁) (hJ₂ : LocalJ WJ₂ J₂) (hJ₃ : LocalJ WJ₃ J₃)
    (fFa : ComFresh (c : Nat) Fa) (fFb : ComFresh (c : Nat) Fb) (fB₃ : ComFresh (c : Nat) B₃)
    (rFc : HRel c Fc' Fc) (rB₁ : HRel c B₁' B₁) (rB₂ : HRel c B₂' B₂)
    (ρ : DensityMat dim)
    (hρ : CleanOn dim ([rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃] ++ (WB₁ ++ WB₂ ++ WB₃)) ρ) :
    c_eval (ccxCom a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc' B₁' B₂' B₃) ρ =
      ccxJunk c x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ (conjBy (ccxP a b c) ρ) := by
  have hc := c.isLt
  have nD : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hD
  obtain ⟨⟨hab, hac, hax, hay, haz⟩, ⟨hbc, hbx, hby, hbz⟩, ⟨hcx, hcy, hcz⟩, ⟨hxy, hxz⟩, hyz⟩ := hD
  have hcR : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], (c : Nat) ≠ r := fun r hr e ↦
    hRD r hr (by rw [← e]; simp)
  have hrel := hrel_ccx a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc' Fc B₁' B₁ B₂' B₂ B₃
    ⟨Ne.symm (nD hac), Ne.symm (nD hbc)⟩ ⟨nD hcx, nD hcy, nD hcz⟩ hcR fFa fFb fB₃ rFc rB₁ rB₂
  rw [hrel ρ]
  -- the conjugated input is still clean on the records and resources
  have hρ' : CleanOn dim ([rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃] ++ (WB₁ ++ WB₂ ++ WB₃))
      (conjBy (hP dim c) ρ) := by
    intro w hw
    have hwc : w ≠ (c : Nat) := by
      rcases List.mem_append.mp hw with h | h
      · exact Ne.symm (hcR w h)
      · exact fun e ↦ (hBD w h).1 (by rw [e]; simp)
    exact suppAt_conjBy _ (pad_u_disjoint_comm' dim c w _ _ (Ne.symm hwc)) (hρ w hw)
  rw [ccz_channel a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc B₁ B₂ B₃ J₁ J₂ J₃
    WB₁ WB₂ WB₃ WJ₁ WJ₂ WJ₃ (by simp [hab, hac, hax, hay, haz, hbc, hbx, hby, hbz, hcx, hcy, hcz, hxy, hxz, hyz,
      List.nodup_cons]) hR hRlt hRD hBlt hBD hJD hW₂ hW₃ hFa hFb hFc hB₁ hB₂ hB₃ hJ₁ hJ₂ hJ₃ _ hρ']
  unfold ccxJunk
  refine congrArg (conjBy (hP dim c))
    (congrArg (cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃) ?_)
  simp only [ccxP, ← conjBy_mul]
  refine congrArg (fun M ↦ conjBy M ρ) ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_sq hc, Matrix.one_mul]


end FormalRV.QParamPPM.CczTeleport
