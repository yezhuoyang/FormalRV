import FormalRV.QParamPPM.CczTeleport.ControlSteps

/-!
# The `|CCZ⟩` template as a channel

`cczCom` is the template as commands: reset the three sites, prepare `|CCZ⟩`, the three
surgeries and three readouts into records, the frames, the three `CZ` fix-up blocks and the three
doubly controlled frames.  On any input clean on its records and resources it is `CCZ` on the
data followed by junk on the ancillas, records and gadget resources (`ccz_channel`).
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
open FormalRV.Compile.Passes.Fusion FormalRV.QParamPPM.CczTeleport
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

section template

variable (a b c x y z : Fin dim) (rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)

/-- Reset the three sites. -/
noncomputable def resetCom : BaseCom dim :=
  Com.useq (mzIntoComC dim x rx) (Com.useq (mzIntoComC dim y ry) (mzIntoComC dim z rz))

/-- `H x; H y; CCX x y z; H z`. -/
noncomputable def prepCom : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H x)) (Com.useq (Com.embedU (BaseUCom.H y))
    (Com.useq (Com.embedU (BaseUCom.CCX x y z)) (Com.embedU (BaseUCom.H z))))

/-- The surgeries `Z_a Z_x`, `Z_b Z_y`, `Z_c Z_z` and the readouts `X_x`, `X_y`, `X_z`. -/
noncomputable def measCom : BaseCom dim :=
  Com.useq (measurementCom dim M m₁ [⟨a, .z⟩, ⟨x, .z⟩])
    (Com.useq (measurementCom dim M m₂ [⟨b, .z⟩, ⟨y, .z⟩])
      (Com.useq (measurementCom dim M m₃ [⟨c, .z⟩, ⟨z, .z⟩])
        (Com.useq (measurementCom dim M s₁ [⟨x, .x⟩])
          (Com.useq (measurementCom dim M s₂ [⟨y, .x⟩]) (measurementCom dim M s₃ [⟨z, .x⟩])))))

variable (Fa Fb Fc B₁ B₂ B₃ : BaseCom dim)

/-- The whole template. -/
noncomputable def cczCom : BaseCom dim :=
  Com.useq (resetCom x y z rx ry rz) (Com.useq (prepCom x y z) (Com.useq (measCom a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃)
    (Com.useq (Com.useq (Com.meas s₁ Fa Com.cskip) (Com.useq (Com.meas s₂ Fb Com.cskip)
        (Com.meas s₃ Fc Com.cskip)))
      (Com.useq (Com.useq (Com.meas m₁ B₁ Com.cskip) (Com.useq (Com.meas m₂ B₂ Com.cskip)
          (Com.meas m₃ B₃ Com.cskip)))
        (Com.useq (Com.meas m₁ (Com.meas m₂ Fc Com.cskip) Com.cskip)
          (Com.useq (Com.meas m₁ (Com.meas m₃ Fb Com.cskip) Com.cskip)
            (Com.meas m₂ (Com.meas m₃ Fa Com.cskip) Com.cskip)))))))

end template

/-! ## Branches -/

/-- The outcomes: surgeries `ma mb mc`, readouts `sx sy sz`. -/
abbrev Idx := ((((((Unit × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)

abbrev Idx.ma (p : Idx) : Bool := p.1.1.1.1.1.2
abbrev Idx.mb (p : Idx) : Bool := p.1.1.1.1.2
abbrev Idx.mc (p : Idx) : Bool := p.1.1.1.2
abbrev Idx.sx (p : Idx) : Bool := p.1.1.2
abbrev Idx.sy (p : Idx) : Bool := p.1.2
abbrev Idx.sz (p : Idx) : Bool := p.2

/-- The input with every record of the branch written. -/
noncomputable def recs (m₁ m₂ m₃ s₁ s₂ s₃ : Nat) (p : Idx) (τ : DensityMat dim) : DensityMat dim :=
  flip s₃ p.sz (flip s₂ p.sy (flip s₁ p.sx (flip m₃ p.mc (flip m₂ p.mb (flip m₁ p.ma τ)))))

/-- The branch's measurement operator. -/
noncomputable def measK (a b c x y z : Fin dim) (p : Idx) : Square dim :=
  projHalf (paulis dim [⟨z, .x⟩]) p.sz * (projHalf (paulis dim [⟨y, .x⟩]) p.sy *
    (projHalf (paulis dim [⟨x, .x⟩]) p.sx * (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) p.mc *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) p.mb *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) p.ma * prepP x y z)))))

/-! ## Facts about the operators -/

theorem within_paulis {S : List Nat} : ∀ (P : PauliProduct), (∀ f ∈ P, f.qubit ∈ S) →
    Within (dim := dim) S (paulis dim P)
  | [], _ => by rw [paulis_nil]; exact Within.one
  | f :: P, h => by
      rw [paulis_cons]
      exact (within_paulis P fun g hg ↦ h g (List.mem_cons_of_mem f hg)).mul
        (Within.pad (h f List.mem_cons_self) _)

theorem uc_eval_H_pad (q : Nat) :
    uc_eval (BaseUCom.H q : BaseUCom dim) = pad_u dim q (rotation (Real.pi / 2) 0 Real.pi) := rfl

theorem within_prepP {S : List Nat} {x y z : Fin dim} (hx : (x : Nat) ∈ S) (hy : (y : Nat) ∈ S)
    (hz : (z : Nat) ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Within S (prepP x y z) := by
  unfold prepP
  rw [FormalRV.SQIRPort.uc_eval_CCX_eq_controlled_CNOT (x : Nat) y z x.isLt y.isLt z.isLt
    (fun h ↦ hxy (Fin.ext h)) (fun h ↦ hxz (Fin.ext h)) (fun h ↦ hyz (Fin.ext h))]
  show Within S (_ * ((_ + _ * pad_ctrl dim y z σx) * _))
  simp only [uc_eval_H_pad, pad_ctrl]
  refine (Within.pad hz _).mul (((Within.pad hx _).add ((Within.pad hx _).mul
    ((Within.pad hy _).add ((Within.pad hy _).mul (Within.pad hz _))))).mul
    ((Within.pad hy _).mul ((Within.pad hx _).mul ((Within.proj hx _).mul
      ((Within.proj hy _).mul (Within.proj hz _))))))

/-- The preparation on a state clean on the three sites. -/
theorem prepCom_eval {x y z : Fin dim} (τ : DensityMat dim) (hx : SuppAt dim x false τ)
    (hy : SuppAt dim y false τ) (hz : SuppAt dim z false τ) :
    c_eval (prepCom x y z) τ = conjBy (prepP x y z) τ := by
  have hE : τ = conjBy (BaseUCom.proj x dim false * (BaseUCom.proj y dim false *
      BaseUCom.proj z dim false)) τ := by
    rw [conjBy_mul, conjBy_mul]
    simp only [conjBy, BaseUCom.proj_conjTranspose]
    rw [suppAt_keep hz, suppAt_keep hy, suppAt_keep hx]
  simp only [prepCom, c_eval_useq_rw, c_eval_embedU_rw]
  conv_lhs => rw [hE]
  simp only [prepP, conjBy_mul]

/-- ★ **The measurements**: after the preparation, the six recorded measurements split the input
into the 64 branches, each with its records written. -/
theorem after_meas (a b c x y z : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (hax : a ≠ x) (hby : b ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hM : M < dim)
    (hRD : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃], r ∉ [(a : Nat), b, c, x, y, z])
    (hRM : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r ≠ M)
    (τ : DensityMat dim) (hτM : SuppAt dim M false τ) :
    c_eval (measCom a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃) (conjBy (prepP x y z) τ) =
      ∑ p : Idx, conjBy (measK a b c x y z p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) := by
  have hin : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z] → (q : Nat) ∈ [(a : Nat), b, c, x, y, z] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  generalize hD6 : [(a : Nat), b, c, x, y, z] = D6 at hin hRD
  have hWP : ∀ P : PauliProduct, (∀ f ∈ P, f.qubit ∈ D6) → Within (dim := dim) D6 (paulis dim P) :=
    fun P hP ↦ within_paulis P hP
  have hWprep : Within D6 (prepP x y z) :=
    within_prepP (hin x (by simp)) (hin y (by simp)) (hin z (by simp)) hxy hxz hyz
  have hMD : M ∉ D6 := hRD M (by simp)
  have notP : ∀ r, r ∉ D6 → ∀ P : PauliProduct, (∀ f ∈ P, f.qubit ∈ D6) →
      r ∉ P.map PFactor.qubit := by
    intro r hr P hP hrP
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hrP
    exact hr (hP f hf)
  have q2 : ∀ (u v : Fin dim), u ∈ [a, b, c, x, y, z] → v ∈ [a, b, c, x, y, z] →
      ∀ f ∈ ([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct), f.qubit ∈ D6 := by
    intro u v hu hv f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hin u hu
    · rw [List.mem_singleton] at hf; subst hf; exact hin v hv
  have q1 : ∀ (u : Fin dim), u ∈ [a, b, c, x, y, z] →
      ∀ f ∈ ([⟨u, .x⟩] : PauliProduct), f.qubit ∈ D6 := by
    intro u hu f hf
    rw [List.mem_singleton] at hf; subst hf; exact hin u hu
  have nd2 : ∀ (u v : Fin dim), u ≠ v →
      (([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct).map PFactor.qubit).Nodup := by
    intro u v huv
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun h ↦ huv (Fin.ext h)
  have lt2 : ∀ (u v : Fin dim), ∀ f ∈ ([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct), f.qubit < dim := by
    intro u v f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact u.isLt
    · rw [List.mem_singleton] at hf; subst hf; exact v.isLt
  have lt1 : ∀ (u : Fin dim), ∀ f ∈ ([⟨u, .x⟩] : PauliProduct), f.qubit < dim := by
    intro u f hf; rw [List.mem_singleton] at hf; subst hf; exact u.isLt
  have flipM : ∀ r, r ≠ M → ∀ (b : Bool) (σ : DensityMat dim), SuppAt dim M false σ →
      SuppAt dim M false (flip r b σ) := fun r hr b σ hσ ↦ flip_supp_other hr b false hσ
  have hm₁ := hRD m₁ (by simp)
  have hm₂ := hRD m₂ (by simp)
  have hm₃ := hRD m₃ (by simp)
  have hs₁ := hRD s₁ (by simp)
  have hs₂ := hRD s₂ (by simp)
  have hs₃ := hRD s₃ (by simp)
  have Pa := q2 a x (by simp) (by simp)
  have Pb := q2 b y (by simp) (by simp)
  have Pc := q2 c z (by simp) (by simp)
  have Px := q1 x (by simp)
  have Py := q1 y (by simp)
  have Pz := q1 z (by simp)
  have W1 : ∀ b₁ : Bool, Within D6 (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * prepP x y z) :=
    fun b₁ ↦ (Within.projHalf' (hWP _ Pa) _).mul hWprep
  have W2 : ∀ b₁ b₂ : Bool, Within D6 (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
      (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * prepP x y z)) :=
    fun b₁ b₂ ↦ (Within.projHalf' (hWP _ Pb) _).mul (W1 b₁)
  have W3 : ∀ b₁ b₂ b₃ : Bool, Within D6 (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * prepP x y z))) :=
    fun b₁ b₂ b₃ ↦ (Within.projHalf' (hWP _ Pc) _).mul (W2 b₁ b₂)
  have W4 : ∀ b₁ b₂ b₃ b₄ : Bool, Within D6 (projHalf (paulis dim [⟨x, .x⟩]) b₄ *
      (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
        (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * prepP x y z)))) :=
    fun b₁ b₂ b₃ b₄ ↦ (Within.projHalf' (hWP _ Px) _).mul (W3 b₁ b₂ b₃)
  have W5 : ∀ b₁ b₂ b₃ b₄ b₅ : Bool, Within D6 (projHalf (paulis dim [⟨y, .x⟩]) b₅ *
      (projHalf (paulis dim [⟨x, .x⟩]) b₄ * (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
        (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * prepP x y z))))) :=
    fun b₁ b₂ b₃ b₄ b₅ ↦ (Within.projHalf' (hWP _ Py) _).mul (W4 b₁ b₂ b₃ b₄)
  simp only [measCom, c_eval_useq_rw]
  rw [show conjBy (prepP x y z) τ = ∑ _u : Unit, conjBy (prepP x y z) τ by simp]
  rw [meas_step M m₁ [⟨a, .z⟩, ⟨x, .z⟩] hM (nd2 a x hax) (lt2 a x) (notP M hMD _ Pa)
    (notP m₁ hm₁ _ Pa) (hRM m₁ (by simp)) (fun _ : Unit ↦ prepP x y z) (fun _ ↦ τ) (fun _ ↦ hτM)
    (fun _ ↦ (hWprep M hMD).proj false) (fun _ ↦ hWprep m₁ hm₁) (hWP _ Pa m₁ hm₁)]
  rw [meas_step M m₂ [⟨b, .z⟩, ⟨y, .z⟩] hM (nd2 b y hby) (lt2 b y) (notP M hMD _ Pb)
    (notP m₂ hm₂ _ Pb) (hRM m₂ (by simp))
    (fun q : Unit × Bool ↦ projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.2 * prepP x y z)
    (fun q ↦ flip m₁ q.2 τ) (fun q ↦ flipM m₁ (hRM m₁ (by simp)) _ _ hτM)
    (fun q ↦ (W1 q.2 M hMD).proj false) (fun q ↦ W1 q.2 m₂ hm₂) (hWP _ Pb m₂ hm₂)]
  rw [meas_step M m₃ [⟨c, .z⟩, ⟨z, .z⟩] hM (nd2 c z hcz) (lt2 c z) (notP M hMD _ Pc)
    (notP m₃ hm₃ _ Pc) (hRM m₃ (by simp))
    (fun q : (Unit × Bool) × Bool ↦ projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.2 *
      (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.2 * prepP x y z))
    (fun q ↦ flip m₂ q.2 (flip m₁ q.1.2 τ))
    (fun q ↦ flipM m₂ (hRM m₂ (by simp)) _ _ (flipM m₁ (hRM m₁ (by simp)) _ _ hτM))
    (fun q ↦ (W2 q.1.2 q.2 M hMD).proj false) (fun q ↦ W2 q.1.2 q.2 m₃ hm₃) (hWP _ Pc m₃ hm₃)]
  rw [meas_step M s₁ [⟨x, .x⟩] hM (by simp) (lt1 x) (notP M hMD _ Px)
    (notP s₁ hs₁ _ Px) (hRM s₁ (by simp))
    (fun q : ((Unit × Bool) × Bool) × Bool ↦ projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) q.2 *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.1.2 *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.2 * prepP x y z)))
    (fun q ↦ flip m₃ q.2 (flip m₂ q.1.2 (flip m₁ q.1.1.2 τ)))
    (fun q ↦ flipM m₃ (hRM m₃ (by simp)) _ _ (flipM m₂ (hRM m₂ (by simp)) _ _
      (flipM m₁ (hRM m₁ (by simp)) _ _ hτM)))
    (fun q ↦ (W3 q.1.1.2 q.1.2 q.2 M hMD).proj false) (fun q ↦ W3 q.1.1.2 q.1.2 q.2 s₁ hs₁)
    (hWP _ Px s₁ hs₁)]
  rw [meas_step M s₂ [⟨y, .x⟩] hM (by simp) (lt1 y) (notP M hMD _ Py)
    (notP s₂ hs₂ _ Py) (hRM s₂ (by simp))
    (fun q : (((Unit × Bool) × Bool) × Bool) × Bool ↦ projHalf (paulis dim [⟨x, .x⟩]) q.2 *
      (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) q.1.2 *
        (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.1.1.2 *
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.1.2 * prepP x y z))))
    (fun q ↦ flip s₁ q.2 (flip m₃ q.1.2 (flip m₂ q.1.1.2 (flip m₁ q.1.1.1.2 τ))))
    (fun q ↦ flipM s₁ (hRM s₁ (by simp)) _ _ (flipM m₃ (hRM m₃ (by simp)) _ _
      (flipM m₂ (hRM m₂ (by simp)) _ _ (flipM m₁ (hRM m₁ (by simp)) _ _ hτM))))
    (fun q ↦ (W4 q.1.1.1.2 q.1.1.2 q.1.2 q.2 M hMD).proj false)
    (fun q ↦ W4 q.1.1.1.2 q.1.1.2 q.1.2 q.2 s₂ hs₂) (hWP _ Py s₂ hs₂)]
  rw [meas_step M s₃ [⟨z, .x⟩] hM (by simp) (lt1 z) (notP M hMD _ Pz)
    (notP s₃ hs₃ _ Pz) (hRM s₃ (by simp))
    (fun q : ((((Unit × Bool) × Bool) × Bool) × Bool) × Bool ↦
      projHalf (paulis dim [⟨y, .x⟩]) q.2 * (projHalf (paulis dim [⟨x, .x⟩]) q.1.2 *
        (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) q.1.1.2 *
          (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.1.1.1.2 *
            (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.1.1.2 * prepP x y z)))))
    (fun q ↦ flip s₂ q.2 (flip s₁ q.1.2 (flip m₃ q.1.1.2 (flip m₂ q.1.1.1.2
      (flip m₁ q.1.1.1.1.2 τ)))))
    (fun q ↦ flipM s₂ (hRM s₂ (by simp)) _ _ (flipM s₁ (hRM s₁ (by simp)) _ _
      (flipM m₃ (hRM m₃ (by simp)) _ _ (flipM m₂ (hRM m₂ (by simp)) _ _
        (flipM m₁ (hRM m₁ (by simp)) _ _ hτM)))))
    (fun q ↦ (W5 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 M hMD).proj false)
    (fun q ↦ W5 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 s₃ hs₃) (hWP _ Pz s₃ hs₃)]
  rfl

/-! ## Records of a branch -/

theorem recs_other {m₁ m₂ m₃ s₁ s₂ s₃ w : Nat} (hw : w ∉ [m₁, m₂, m₃, s₁, s₂, s₃]) (p : Idx)
    (b : Bool) {τ : DensityMat dim} (h : SuppAt dim w b τ) :
    SuppAt dim w b (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  unfold recs
  exact flip_supp_other (Ne.symm h6) _ _ (flip_supp_other (Ne.symm h5) _ _
    (flip_supp_other (Ne.symm h4) _ _ (flip_supp_other (Ne.symm h3) _ _
      (flip_supp_other (Ne.symm h2) _ _ (flip_supp_other (Ne.symm h1) _ _ h)))))

/-- The six records of a branch, distinct and clean beforehand, hold its outcomes. -/
theorem recs_supp {m₁ m₂ m₃ s₁ s₂ s₃ : Nat} (hR : [m₁, m₂, m₃, s₁, s₂, s₃].Nodup)
    (hlt : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r < dim) (p : Idx) {τ : DensityMat dim}
    (hτ : CleanOn dim [m₁, m₂, m₃, s₁, s₂, s₃] τ) :
    SuppAt dim m₁ p.ma (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) ∧
      SuppAt dim m₂ p.mb (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) ∧
      SuppAt dim m₃ p.mc (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) ∧
      SuppAt dim s₁ p.sx (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) ∧
      SuppAt dim s₂ p.sy (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) ∧
      SuppAt dim s₃ p.sz (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR
  obtain ⟨⟨a12, a13, a14, a15, a16⟩, ⟨a23, a24, a25, a26⟩, ⟨a34, a35, a36⟩, ⟨a45, a46⟩, ⟨a56, -⟩⟩ := hR
  have l : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r < dim := hlt
  have c : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], SuppAt dim r false τ := hτ
  unfold recs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact flip_supp_other (Ne.symm a16) _ _ (flip_supp_other (Ne.symm a15) _ _ (flip_supp_other (Ne.symm a14) _ _
      (flip_supp_other (Ne.symm a13) _ _ (flip_supp_other (Ne.symm a12) _ _
        (flip_supp_self (l m₁ (by simp)) _ (c m₁ (by simp)))))))
  · exact flip_supp_other (Ne.symm a26) _ _ (flip_supp_other (Ne.symm a25) _ _ (flip_supp_other (Ne.symm a24) _ _
      (flip_supp_other (Ne.symm a23) _ _ (flip_supp_self (l m₂ (by simp)) _
        (flip_supp_other a12 _ _ (c m₂ (by simp)))))))
  · exact flip_supp_other (Ne.symm a36) _ _ (flip_supp_other (Ne.symm a35) _ _ (flip_supp_other (Ne.symm a34) _ _
      (flip_supp_self (l m₃ (by simp)) _ (flip_supp_other a23 _ _
        (flip_supp_other a13 _ _ (c m₃ (by simp)))))))
  · exact flip_supp_other (Ne.symm a46) _ _ (flip_supp_other (Ne.symm a45) _ _ (flip_supp_self (l s₁ (by simp)) _
      (flip_supp_other a34 _ _ (flip_supp_other a24 _ _
        (flip_supp_other a14 _ _ (c s₁ (by simp)))))))
  · exact flip_supp_other (Ne.symm a56) _ _ (flip_supp_self (l s₂ (by simp)) _
      (flip_supp_other a45 _ _ (flip_supp_other a35 _ _
        (flip_supp_other a25 _ _ (flip_supp_other a15 _ _
          (c s₂ (by simp)))))))
  · exact flip_supp_self (l s₃ (by simp)) _ (flip_supp_other a56 _ _
      (flip_supp_other a46 _ _ (flip_supp_other a36 _ _
        (flip_supp_other a26 _ _ (flip_supp_other a16 _ _
          (c s₃ (by simp)))))))

theorem recs_conj {m₁ m₂ m₃ s₁ s₂ s₃ : Nat} {U : Square dim}
    (hU : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], CommutesAt U r) (p : Idx) (τ : DensityMat dim) :
    conjBy U (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) = recs m₁ m₂ m₃ s₁ s₂ s₃ p (conjBy U τ) := by
  unfold recs
  rw [flip_comm (hU s₃ (by simp)), flip_comm (hU s₂ (by simp)), flip_comm (hU s₁ (by simp)),
    flip_comm (hU m₃ (by simp)), flip_comm (hU m₂ (by simp)), flip_comm (hU m₁ (by simp))]

/-! ## The reset -/

theorem uc_eval_X_pad (q : Nat) : uc_eval (BaseUCom.X q : BaseUCom dim) = pad_u dim q σx := by
  show pad_u dim q (rotation Real.pi 0 Real.pi) = _
  rw [rotation_X]

theorem mzInto_commutes {A rr : Nat} {U : Square dim} (hA : CommutesAt U A) (hr : CommutesAt U rr) :
    ComCommutesOp U (mzIntoComC dim A rr) := by
  simp only [mzIntoComC, ComCommutesOp, uc_eval_X_pad]
  exact ⟨⟨(hA.proj true).symm, (hA.proj false).symm, (hr σx).symm, trivial⟩,
    ⟨(hr.proj true).symm, (hr.proj false).symm, (hA σx).symm, trivial⟩⟩

theorem resetCom_conj {x y z : Fin dim} {rx ry rz : Nat} {U : Square dim}
    (hU : ∀ w ∈ [(x : Nat), y, z, rx, ry, rz], CommutesAt U w) (ρ : DensityMat dim) :
    conjBy U (c_eval (resetCom x y z rx ry rz) ρ) = c_eval (resetCom x y z rx ry rz) (conjBy U ρ) := by
  have h := resourceLocal_c_eval U (resetCom x y z rx ry rz)
    ⟨mzInto_commutes (hU x (by simp)) (hU rx (by simp)),
      mzInto_commutes (hU y (by simp)) (hU ry (by simp)),
      mzInto_commutes (hU z (by simp)) (hU rz (by simp))⟩ ρ
  simpa only [conjBy] using h

/-! ## The branch operators after the classical steps -/

/-- `Z_u` when `s`. -/
noncomputable abbrev Fz (u : Nat) (s : Bool) : Square dim := if s then pad_u dim u σz else 1

/-- `CZ(u, v)` when `s`. -/
noncomputable abbrev Cz (u v : Nat) (s : Bool) : Square dim := if s then czN u v else 1

section branches

variable (a b c x y z : Fin dim)

noncomputable def K15 (p : Idx) : Square dim :=
  Fz a (p.mb && p.mc) * (Fz b (p.ma && p.mc) * (Fz c (p.ma && p.mb) *
    (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma *
      (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))))))))

/-- The ancillas' readout states of a branch. -/
noncomputable def ancP (p : Idx) : Square dim :=
  pad_u dim x (FormalRV.Compile.Passes.Fusion.col 1 (if p.sx then -1 else 1)) *
    (pad_u dim y (FormalRV.Compile.Passes.Fusion.col 1 (if p.sy then -1 else 1)) *
      pad_u dim z (FormalRV.Compile.Passes.Fusion.col 1 (if p.sz then -1 else 1)))

/-- The branch's scalar. -/
noncomputable def cw (p : Idx) : ℂ :=
  (if p.ma && p.mb && p.mc then -1 else 1 : ℂ) *
    (((Real.sqrt 8 : ℂ))⁻¹ * (kap p.sx p.ma * kap p.sy p.mb * kap p.sz p.mc))

theorem paulis_zz {u v : Nat} (huv : u ≠ v) :
    paulis dim [⟨u, .z⟩, ⟨v, .z⟩] = pad_u dim u σz * pad_u dim v σz := by
  rw [show paulis dim [⟨u, .z⟩, ⟨v, .z⟩] = pad_u dim v σz * pad_u dim u σz by
    simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]]
  exact pad_u_disjoint_comm' dim v u σz σz (Ne.symm huv)

theorem K15_eq (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (p : Idx) :
    K15 a b c x y z p = cw p • (cczP a b c * ancP x y z p) := by
  have h := branch_pad hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz
    p.ma p.mb p.mc p.sx p.sy p.sz
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  simp only [K15, measK, paulis_x, paulis_zz (nx hax), paulis_zz (nx hby), paulis_zz (nx hcz),
    Fz, Cz, czN, czP, cw, ancP] at h ⊢
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

end branches

/-- The junk of fired gadgets, block by block. -/
noncomputable def G₁ (J₁ : DensityMat dim → DensityMat dim) (p : Idx) :
    DensityMat dim → DensityMat dim :=
  if p.ma then J₁ ∘ id else id

noncomputable def G₂ (J₁ J₂ : DensityMat dim → DensityMat dim) (p : Idx) :
    DensityMat dim → DensityMat dim :=
  if p.mb then J₂ ∘ G₁ J₁ p else G₁ J₁ p

noncomputable def G₃ (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (p : Idx) :
    DensityMat dim → DensityMat dim :=
  if p.mc then J₃ ∘ G₂ J₁ J₂ p else G₂ J₁ J₂ p

/-- Set the three reset records to `0`: the identity on the inputs the template admits, and it
makes the reset land the sites in `|0⟩` on every input. -/
noncomputable def cleanCom (rx ry rz : Nat) : BaseCom dim :=
  Com.useq (Com.meas rx (Com.embedU (BaseUCom.X rx)) Com.cskip)
    (Com.useq (Com.meas ry (Com.embedU (BaseUCom.X ry)) Com.cskip)
      (Com.meas rz (Com.embedU (BaseUCom.X rz)) Com.cskip))

theorem cleanOne {r : Nat} {σ : DensityMat dim} (h : SuppAt dim r false σ) :
    c_eval (Com.meas r (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) σ = σ := by
  rw [c_eval_meas_X, suppAt_kill_ft h, Matrix.mul_zero, Matrix.zero_mul, zero_add, suppAt_keep h]

theorem cleanCom_id {rx ry rz : Nat} {σ : DensityMat dim} (hx : SuppAt dim rx false σ)
    (hy : SuppAt dim ry false σ) (hz : SuppAt dim rz false σ) :
    c_eval (cleanCom rx ry rz) σ = σ := by
  simp only [cleanCom, c_eval_useq_rw]
  rw [cleanOne hx, cleanOne hy, cleanOne hz]

/-- ★ **The template's junk**: for each branch, its gadgets' junk, its weight, the ancillas'
readout states and the written records, after the reset. -/
noncomputable def cczJunk (x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (σ : DensityMat dim) : DensityMat dim :=
  ∑ p : Idx, G₃ J₁ J₂ J₃ p ((cw p * star (cw p)) • conjBy (ancP x y z p)
    (recs m₁ m₂ m₃ s₁ s₂ s₃ p (c_eval (resetCom x y z rx ry rz)
      (c_eval (cleanCom rx ry rz) σ))))

/-! ## The channel -/

set_option maxHeartbeats 1000000 in
/-- ★★ **The `|CCZ⟩` template is `CCZ` followed by junk.**  On every input clean on the template's
records, the reset records and the fix-up gadgets' resources, the template's command is `CCZ` on
the data `a b c`, followed by `cczJunk`, which acts only on the sites, records and gadget wires. -/
theorem ccz_channel (a b c x y z : Fin dim) (rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (Fa Fb Fc B₁ B₂ B₃ : BaseCom dim) (J₁ J₂ J₃ : DensityMat dim → DensityMat dim)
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
    (ρ : DensityMat dim)
    (hρ : CleanOn dim ([rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃] ++ (WB₁ ++ WB₂ ++ WB₃)) ρ) :
    c_eval (cczCom a b c x y z rx ry rz M m₁ m₂ m₃ s₁ s₂ s₃ Fa Fb Fc B₁ B₂ B₃) ρ =
      cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ (conjBy (cczP a b c) ρ) := by
  -- distinctness
  have hD' := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hD'
  obtain ⟨⟨hab, hac, hax, hay, haz⟩, ⟨hbc, hbx, hby, hbz⟩, ⟨hcx, hcy, hcz⟩, ⟨hxy, hxz⟩,
    ⟨hyz, -⟩⟩ := hD'
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩,
    ⟨z1, z2, z3, z4, z5, z6, z7⟩, ⟨M1, M2, M3, M4, M5, M6⟩, _, _, _, _, _⟩ := hR'
  set D6 : List Nat := [(a : Nat), b, c, x, y, z] with hD6
  have inD : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z] → (q : Nat) ∈ D6 := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hD6]
  have Wz : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z] → Within D6 (pad_u dim q σz) :=
    fun q hq ↦ Within.pad (inD q hq) _
  have Wcz : ∀ u v : Fin dim, u ∈ [a, b, c, x, y, z] → v ∈ [a, b, c, x, y, z] →
      Within D6 (czN (dim := dim) u v) := fun u v hu hv ↦
    (Within.eigP' (Wz u hu)).add ((Within.eigM' (Wz u hu)).mul (Wz v hv))
  have Wmeas : ∀ p : Idx, Within D6 (measK a b c x y z p) := by
    intro p
    have q2 : ∀ (u v : Fin dim), u ∈ [a, b, c, x, y, z] → v ∈ [a, b, c, x, y, z] →
        ∀ f ∈ ([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct), f.qubit ∈ D6 := by
      intro u v hu hv f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact inD u hu
      · rw [List.mem_singleton] at hf; subst hf; exact inD v hv
    have q1 : ∀ (u : Fin dim), u ∈ [a, b, c, x, y, z] →
        ∀ f ∈ ([⟨u, .x⟩] : PauliProduct), f.qubit ∈ D6 := by
      intro u hu f hf
      rw [List.mem_singleton] at hf; subst hf; exact inD u hu
    unfold measK
    exact (Within.projHalf' (within_paulis _ (q1 z (by simp))) _).mul
      ((Within.projHalf' (within_paulis _ (q1 y (by simp))) _).mul
      ((Within.projHalf' (within_paulis _ (q1 x (by simp))) _).mul
      ((Within.projHalf' (within_paulis _ (q2 c z (by simp) (by simp))) _).mul
      ((Within.projHalf' (within_paulis _ (q2 b y (by simp) (by simp))) _).mul
      ((Within.projHalf' (within_paulis _ (q2 a x (by simp) (by simp))) _).mul
      (within_prepP (inD x (by simp)) (inD y (by simp)) (inD z (by simp)) hxy hxz hyz))))))
  -- the wires outside the data and the sites
  have nD : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], r ∉ D6 := hRD
  have nDB : ∀ w ∈ WB₁ ++ WB₂ ++ WB₃, w ∉ D6 := fun w hw ↦ (hBD w hw).1
  have nDJ : ∀ w ∈ WJ₁ ++ WJ₂ ++ WJ₃, w ∉ D6 := fun w hw ↦ (hJD w hw).1
  have hMD : M ∉ D6 := nD M (by simp)
  have hm₁ : m₁ ∉ D6 := nD m₁ (by simp)
  have hm₂ : m₂ ∉ D6 := nD m₂ (by simp)
  have hm₃ : m₃ ∉ D6 := nD m₃ (by simp)
  have hs₁ : s₁ ∉ D6 := nD s₁ (by simp)
  have hs₂ : s₂ ∉ D6 := nD s₂ (by simp)
  have hs₃ : s₃ ∉ D6 := nD s₃ (by simp)
  -- the reset
  have hρw : ∀ w ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃] ++ (WB₁ ++ WB₂ ++ WB₃),
      SuppAt dim w false ρ := hρ
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  have rD : ∀ r ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃], r ≠ x ∧ r ≠ y ∧ r ≠ z := by
    intro r hr
    have := nD r hr
    simp only [hD6, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  have reset_eq : c_eval (resetCom x y z rx ry rz) ρ = c_eval (mzIntoComC dim z rz)
      (c_eval (mzIntoComC dim y ry) (c_eval (mzIntoComC dim x rx) ρ)) := by
    simp only [resetCom, c_eval_useq_rw]
  have fresh3 : ∀ w, w < dim → w ≠ x → w ≠ y → w ≠ z → w ≠ rx → w ≠ ry → w ≠ rz →
      SuppAt dim w false ρ → SuppAt dim w false (c_eval (resetCom x y z rx ry rz) ρ) := by
    intro w hw h1 h2 h3 h4 h5 h6 hρ'
    rw [reset_eq]
    exact suppAt_c_eval_of_fresh hw _ (mzInto_fresh h3 h6) (suppAt_c_eval_of_fresh hw _
      (mzInto_fresh h2 h5) (suppAt_c_eval_of_fresh hw _ (mzInto_fresh h1 h4) hρ'))
  obtain ⟨rxx, rxy, rxz⟩ := rD rx (by simp)
  obtain ⟨ryx, ryy, ryz⟩ := rD ry (by simp)
  obtain ⟨rzx, rzy, rzz⟩ := rD rz (by simp)
  have hτx : SuppAt dim x false (c_eval (resetCom x y z rx ry rz) ρ) := by
    rw [reset_eq]
    exact suppAt_c_eval_of_fresh x.isLt _ (mzInto_fresh (nx hxz) (Ne.symm rzx))
      (suppAt_c_eval_of_fresh x.isLt _ (mzInto_fresh (nx hxy) (Ne.symm ryx))
        (mzInto_lands_clean dim x rx x.isLt (hRlt rx (by simp)) (Ne.symm rxx) ρ
          (hρw rx (by simp))))
  have hτy : SuppAt dim y false (c_eval (resetCom x y z rx ry rz) ρ) := by
    rw [reset_eq]
    exact suppAt_c_eval_of_fresh y.isLt _ (mzInto_fresh (nx hyz) (Ne.symm rzy))
      (mzInto_lands_clean dim y ry y.isLt (hRlt ry (by simp)) (Ne.symm ryy) _
        (suppAt_c_eval_of_fresh (hRlt ry (by simp)) _ (mzInto_fresh ryx (fun h ↦ x1 h.symm))
          (hρw ry (by simp))))
  have hτz : SuppAt dim z false (c_eval (resetCom x y z rx ry rz) ρ) := by
    rw [reset_eq]
    exact mzInto_lands_clean dim z rz z.isLt (hRlt rz (by simp)) (Ne.symm rzz) _
      (suppAt_c_eval_of_fresh (hRlt rz (by simp)) _ (mzInto_fresh rzy (fun h ↦ y1 h.symm))
        (suppAt_c_eval_of_fresh (hRlt rz (by simp)) _ (mzInto_fresh rzx (fun h ↦ x2 h.symm))
          (hρw rz (by simp))))
  -- every other clean wire stays clean through the reset
  have hτo : ∀ w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃] ++ (WB₁ ++ WB₂ ++ WB₃),
      SuppAt dim w false (c_eval (resetCom x y z rx ry rz) ρ) := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have hw' : w ∈ [rx, ry, rz, M, m₁, m₂, m₃, s₁, s₂, s₃] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨wx, wy, wz⟩ := rD w hw'
      have hne : w ≠ rx ∧ w ≠ ry ∧ w ≠ rz := by
        have hRt := hR
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hRt
        refine ⟨fun h ↦ hRt.1 ?_, fun h ↦ hRt.2.1 ?_, fun h ↦ hRt.2.2.1 ?_⟩
        · rw [← h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
        · rw [← h]; exact List.mem_cons_of_mem _ hw
        · rw [← h]; exact hw
      exact fresh3 w (hRlt w hw') wx wy wz hne.1 hne.2.1 hne.2.2
        (hρw w (List.mem_append_left _ hw'))
    · have hb := hBD w hw
      have hbD := hb.1
      have hbR := hb.2
      simp only [hD6, List.mem_cons, List.not_mem_nil, or_false, not_or] at hbD hbR
      exact fresh3 w (hBlt w hw) hbD.2.2.2.1 hbD.2.2.2.2.1 hbD.2.2.2.2.2 hbR.1 hbR.2.1
        hbR.2.2.1 (hρw w (List.mem_append_right _ hw))
  generalize hτ : c_eval (resetCom x y z rx ry rz) ρ = τ at hτx hτy hτz hτo
  have hτM : SuppAt dim M false τ := hτo M (by simp)
  have hτR : CleanOn dim [m₁, m₂, m₃, s₁, s₂, s₃] τ := fun w hw ↦ hτo w (List.mem_append_left _ (List.mem_cons_of_mem _ hw))
  have hRn6 : [m₁, m₂, m₃, s₁, s₂, s₃].Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hR).2).2).2).2
  have hsupp := fun p ↦ recs_supp hRn6 (fun r hr ↦ hRlt r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))) p hτR
  have notR : ∀ w, w ∈ M :: (WB₁ ++ WB₂ ++ WB₃) → w ∉ [m₁, m₂, m₃, s₁, s₂, s₃] := by
    intro w hw hwR
    rcases List.mem_cons.mp hw with rfl | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwR
      rcases hwR with h | h | h | h | h | h
      · exact M1 h
      · exact M2 h
      · exact M3 h
      · exact M4 h
      · exact M5 h
      · exact M6 h
    · exact (hBD w hw).2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hwR))))
  have hTB : ∀ (WB : List Nat), (∀ w ∈ WB, w ∈ WB₁ ++ WB₂ ++ WB₃) → ∀ p : Idx,
      CleanOn dim (M :: WB) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) := by
    intro WB hWB p w hw
    have hw' : w ∈ M :: (WB₁ ++ WB₂ ++ WB₃) := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hWB w hw)
    exact recs_other (notR w hw') p false (hτo w (by
      rcases List.mem_cons.mp hw' with rfl | hw'
      · simp
      · exact List.mem_append_right _ hw'))
  have hRM : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r ≠ M := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h ↦ M1 h.symm
    · exact fun h ↦ M2 h.symm
    · exact fun h ↦ M3 h.symm
    · exact fun h ↦ M4 h.symm
    · exact fun h ↦ M5 h.symm
    · exact fun h ↦ M6 h.symm
  -- the run
  simp only [cczCom, c_eval_useq_rw]
  rw [hτ, prepCom_eval τ hτx hτy hτz, after_meas a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃ hax hby hcz
    hxy hxz hyz (hRlt M (by simp)) (fun r hr ↦ nD r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))) hRM τ hτM]
  -- the frames
  have K7W : ∀ p : Idx, Within D6 (Fz (dim := dim) a p.sx * measK a b c x y z p) :=
    fun p ↦ (Within.ite (Wz a (by simp))).mul (Wmeas p)
  have K8W : ∀ p : Idx, Within D6 (Fz (dim := dim) b p.sy * (Fz a p.sx * measK a b c x y z p)) :=
    fun p ↦ (Within.ite (Wz b (by simp))).mul (K7W p)
  have K9W : ∀ p : Idx, Within D6 (Fz (dim := dim) c p.sz * (Fz b p.sy * (Fz a p.sx *
      measK a b c x y z p))) := fun p ↦ (Within.ite (Wz c (by simp))).mul (K8W p)
  have e₁ : c_eval (Com.meas s₁ Fa Com.cskip)
      (∑ p : Idx, conjBy (measK a b c x y z p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) =
      ∑ p : Idx, conjBy (Fz a p.sx * measK a b c x y z p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) :=
    frame_step s₁ Fa (pad_u dim a σz) hFa [] (fun w hw ↦ absurd hw List.not_mem_nil)
      (fun _ ↦ id) (fun _ ↦ LocalJ.id []) List.not_mem_nil _ (fun p ↦ Wmeas p s₁ hs₁) _
      (fun p ↦ p.sx) (fun p ↦ (hsupp p).2.2.2.1)
  have e₂ : c_eval (Com.meas s₂ Fb Com.cskip)
      (∑ p : Idx, conjBy (Fz a p.sx * measK a b c x y z p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) =
      ∑ p : Idx, conjBy (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) :=
    frame_step s₂ Fb (pad_u dim b σz) hFb [] (fun w hw ↦ absurd hw List.not_mem_nil)
      (fun _ ↦ id) (fun _ ↦ LocalJ.id []) List.not_mem_nil _ (fun p ↦ K7W p s₂ hs₂) _
      (fun p ↦ p.sy) (fun p ↦ (hsupp p).2.2.2.2.1)
  have e₃ : c_eval (Com.meas s₃ Fc Com.cskip)
      (∑ p : Idx, conjBy (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) =
      ∑ p : Idx, conjBy (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p)))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) :=
    frame_step s₃ Fc (pad_u dim c σz) hFc [] (fun w hw ↦ absurd hw List.not_mem_nil)
      (fun _ ↦ id) (fun _ ↦ LocalJ.id []) List.not_mem_nil _ (fun p ↦ K8W p s₃ hs₃) _
      (fun p ↦ p.sz) (fun p ↦ (hsupp p).2.2.2.2.2)
  -- the fix-up blocks
  have wB₁ : ∀ w ∈ WB₁, w ∈ WB₁ ++ WB₂ ++ WB₃ := fun w hw ↦ by simp [hw]
  have wB₂ : ∀ w ∈ WB₂, w ∈ WB₁ ++ WB₂ ++ WB₃ := fun w hw ↦ by simp [hw]
  have wB₃ : ∀ w ∈ WB₃, w ∈ WB₁ ++ WB₂ ++ WB₃ := fun w hw ↦ by simp [hw]
  have wJ₁ : ∀ w ∈ WJ₁, w ∈ WJ₁ ++ WJ₂ ++ WJ₃ := fun w hw ↦ by simp [hw]
  have wJ₁₂ : ∀ w ∈ WJ₁ ++ WJ₂, w ∈ WJ₁ ++ WJ₂ ++ WJ₃ := fun w hw ↦ by
    rcases List.mem_append.mp hw with h | h <;> simp [h]
  have KB : ∀ (K : Square dim), Within D6 K → ∀ (WB : List Nat),
      (∀ w ∈ WB, w ∈ WB₁ ++ WB₂ ++ WB₃) → ∀ w ∈ M :: WB, CommutesAt K w := by
    intro K hK WB hWB w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hK _ hMD
    · exact hK w (nDB w (hWB w hw))
  have JR : ∀ w ∈ WJ₁ ++ WJ₂ ++ WJ₃, w ∉ [M, m₁, m₂, m₃, s₁, s₂, s₃] := fun w hw ↦ (hJD w hw).2
  have rJ : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃], ∀ (WJ : List Nat),
      (∀ w ∈ WJ, w ∈ WJ₁ ++ WJ₂ ++ WJ₃) → r ∉ WJ := fun r hr WJ hWJ hrJ ↦
    JR r (hWJ r hrJ) hr
  have CJ : ∀ (C : Square dim), Within D6 C → ∀ (WJ : List Nat),
      (∀ w ∈ WJ, w ∈ WJ₁ ++ WJ₂ ++ WJ₃) → ∀ w ∈ WJ, CommutesAt C w :=
    fun C hC WJ hWJ w hw ↦ hC w (nDJ w (hWJ w hw))
  have G1L : ∀ p, LocalJ WJ₁ (G₁ J₁ p) := by
    intro p; unfold G₁; split
    · simpa only [Function.comp_id] using hJ₁
    · exact LocalJ.id _
  have G2L : ∀ p, LocalJ (WJ₁ ++ WJ₂) (G₂ J₁ J₂ p) := by
    intro p; unfold G₂; split
    · exact (G1L p).comp hJ₂
    · exact (G1L p).mono fun w hw ↦ List.mem_append_left _ hw
  have G3L : ∀ p, LocalJ (WJ₁ ++ WJ₂ ++ WJ₃) (G₃ J₁ J₂ J₃ p) := by
    intro p; unfold G₃; split
    · exact (G2L p).comp hJ₃
    · exact (G2L p).mono fun w hw ↦ List.mem_append_left _ hw
  have hMJ₁ : ∀ w ∈ M :: WB₂, w ∉ WJ₁ := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact rJ _ (by simp) WJ₁ wJ₁
    · exact hW₂ w hw
  have hMJ₁₂ : ∀ w ∈ M :: WB₃, w ∉ WJ₁ ++ WJ₂ := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact rJ _ (by simp) _ wJ₁₂
    · exact hW₃ w hw
  have K10W : ∀ p : Idx, Within D6 (Cz (dim := dim) b c p.ma * (Fz c p.sz * (Fz b p.sy *
      (Fz a p.sx * measK a b c x y z p)))) :=
    fun p ↦ (Within.ite (Wcz b c (by simp) (by simp))).mul (K9W p)
  have K11W : ∀ p : Idx, Within D6 (Cz (dim := dim) a c p.mb * (Cz b c p.ma * (Fz c p.sz *
      (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))))) :=
    fun p ↦ (Within.ite (Wcz a c (by simp) (by simp))).mul (K10W p)
  have K12W : ∀ p : Idx, Within D6 (Cz (dim := dim) a b p.mc * (Cz a c p.mb * (Cz b c p.ma *
      (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p)))))) :=
    fun p ↦ (Within.ite (Wcz a b (by simp) (by simp))).mul (K11W p)
  have e₄ : c_eval (Com.meas m₁ B₁ Com.cskip)
      (∑ p : Idx, conjBy (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p)))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) =
      ∑ p : Idx, G₁ J₁ p (conjBy (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
        measK a b c x y z p)))) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    block_step m₁ B₁ (czN b c) J₁ (M :: WB₁) hB₁ [] (fun w hw ↦ absurd hw List.not_mem_nil)
      (fun _ ↦ id) (fun _ ↦ LocalJ.id []) List.not_mem_nil (fun w _ ↦ List.not_mem_nil) _
      (fun p ↦ K9W p m₁ hm₁) (fun p ↦ KB _ (K9W p) WB₁ wB₁) _ (fun p ↦ p.ma)
      (fun p ↦ (hsupp p).1) (hTB WB₁ wB₁)
  have e₅ : c_eval (Com.meas m₂ B₂ Com.cskip)
      (∑ p : Idx, G₁ J₁ p (conjBy (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
        measK a b c x y z p)))) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ))) =
      ∑ p : Idx, G₂ J₁ J₂ p (conjBy (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy *
        (Fz a p.sx * measK a b c x y z p))))) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    block_step m₂ B₂ (czN a c) J₂ (M :: WB₂) hB₂ WJ₁
      (CJ _ (Wcz a c (by simp) (by simp)) WJ₁ wJ₁) (G₁ J₁) G1L (rJ m₂ (by simp) WJ₁ wJ₁) hMJ₁ _
      (fun p ↦ K10W p m₂ hm₂) (fun p ↦ KB _ (K10W p) WB₂ wB₂) _ (fun p ↦ p.mb)
      (fun p ↦ (hsupp p).2.1) (hTB WB₂ wB₂)
  have e₆ : c_eval (Com.meas m₃ B₃ Com.cskip)
      (∑ p : Idx, G₂ J₁ J₂ p (conjBy (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy *
        (Fz a p.sx * measK a b c x y z p))))) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ))) =
      ∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma *
        (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    block_step m₃ B₃ (czN a b) J₃ (M :: WB₃) hB₃ (WJ₁ ++ WJ₂)
      (CJ _ (Wcz a b (by simp) (by simp)) _ wJ₁₂) (G₂ J₁ J₂) G2L (rJ m₃ (by simp) _ wJ₁₂) hMJ₁₂ _
      (fun p ↦ K11W p m₃ hm₃) (fun p ↦ KB _ (K11W p) WB₃ wB₃) _ (fun p ↦ p.mc)
      (fun p ↦ (hsupp p).2.2.1) (hTB WB₃ wB₃)
  -- the doubly controlled frames
  have wJ : ∀ w ∈ WJ₁ ++ WJ₂ ++ WJ₃, w ∈ WJ₁ ++ WJ₂ ++ WJ₃ := fun w hw ↦ hw
  have K13W : ∀ p : Idx, Within D6 (Fz (dim := dim) c (p.ma && p.mb) * (Cz a b p.mc *
      (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
        measK a b c x y z p))))))) :=
    fun p ↦ (Within.ite (Wz c (by simp))).mul (K12W p)
  have K14W : ∀ p : Idx, Within D6 (Fz (dim := dim) b (p.ma && p.mc) * (Fz c (p.ma && p.mb) *
      (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
        measK a b c x y z p)))))))) :=
    fun p ↦ (Within.ite (Wz b (by simp))).mul (K13W p)
  have e₇ : c_eval (Com.meas m₁ (Com.meas m₂ Fc Com.cskip) Com.cskip)
      (∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma *
        (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ))) =
      ∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Fz c (p.ma && p.mb) * (Cz a b p.mc * (Cz a c p.mb *
        (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p)))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    nested_step m₁ m₂ Fc (pad_u dim c σz) hFc _ (CJ _ (Wz c (by simp)) _ wJ) _ G3L
      (rJ m₁ (by simp) _ wJ) (rJ m₂ (by simp) _ wJ) _ (fun p ↦ K12W p m₁ hm₁)
      (fun p ↦ K12W p m₂ hm₂) _ (fun p ↦ p.ma) (fun p ↦ p.mb) (fun p ↦ (hsupp p).1)
      (fun p ↦ (hsupp p).2.1)
  have e₈ : c_eval (Com.meas m₁ (Com.meas m₃ Fb Com.cskip) Com.cskip)
      (∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Fz c (p.ma && p.mb) * (Cz a b p.mc * (Cz a c p.mb *
        (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx * measK a b c x y z p)))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ))) =
      ∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Fz b (p.ma && p.mc) * (Fz c (p.ma && p.mb) *
        (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
          measK a b c x y z p))))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    nested_step m₁ m₃ Fb (pad_u dim b σz) hFb _ (CJ _ (Wz b (by simp)) _ wJ) _ G3L
      (rJ m₁ (by simp) _ wJ) (rJ m₃ (by simp) _ wJ) _ (fun p ↦ K13W p m₁ hm₁)
      (fun p ↦ K13W p m₃ hm₃) _ (fun p ↦ p.ma) (fun p ↦ p.mc) (fun p ↦ (hsupp p).1)
      (fun p ↦ (hsupp p).2.2.1)
  have e₉ : c_eval (Com.meas m₂ (Com.meas m₃ Fa Com.cskip) Com.cskip)
      (∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (Fz b (p.ma && p.mc) * (Fz c (p.ma && p.mb) *
        (Cz a b p.mc * (Cz a c p.mb * (Cz b c p.ma * (Fz c p.sz * (Fz b p.sy * (Fz a p.sx *
          measK a b c x y z p))))))))
        (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ))) =
      ∑ p : Idx, G₃ J₁ J₂ J₃ p (conjBy (K15 a b c x y z p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ)) :=
    nested_step m₂ m₃ Fa (pad_u dim a σz) hFa _ (CJ _ (Wz a (by simp)) _ wJ) _ G3L
      (rJ m₂ (by simp) _ wJ) (rJ m₃ (by simp) _ wJ) _ (fun p ↦ K14W p m₂ hm₂)
      (fun p ↦ K14W p m₃ hm₃) _ (fun p ↦ p.mb) (fun p ↦ p.mc) (fun p ↦ (hsupp p).2.1)
      (fun p ↦ (hsupp p).2.2.1)
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]
  -- each branch is `CCZ` on the data
  have Wccz : Within [(a : Nat), b, c] (cczP a b c) :=
    Within.diag3' (Within.pad (by simp) _) (Within.pad (by simp) _) (Within.pad (by simp) _) _
  have nabc : ∀ w, w ∉ D6 → w ∉ [(a : Nat), b, c] := by
    intro w hw h
    apply hw
    rw [hD6]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> simp [h]
  have xyz : ∀ q : Fin dim, q ∈ [x, y, z] → (q : Nat) ∉ [(a : Nat), b, c] := by
    intro q hq h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq h
    rcases hq with rfl | rfl | rfl <;> rcases h with h | h | h
    · exact hax (Fin.ext h).symm
    · exact hbx (Fin.ext h).symm
    · exact hcx (Fin.ext h).symm
    · exact hay (Fin.ext h).symm
    · exact hby (Fin.ext h).symm
    · exact hcy (Fin.ext h).symm
    · exact haz (Fin.ext h).symm
    · exact hbz (Fin.ext h).symm
    · exact hcz (Fin.ext h).symm
  have comm : ∀ p, cczP a b c * ancP x y z p = ancP x y z p * cczP a b c := by
    intro p
    unfold ancP
    rw [← Matrix.mul_assoc, Wccz x (xyz x (by simp)) _, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cczP a b c) (pad_u dim y _), Wccz y (xyz y (by simp)) _,
      Matrix.mul_assoc, Wccz z (xyz z (by simp)) _]
    simp only [Matrix.mul_assoc]
  unfold cczJunk
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrc : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], CommutesAt (cczP a b c) r := fun r hr ↦
    Wccz r (nabc r (nD r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))))
  have hxc : ∀ w ∈ [(x : Nat), y, z, rx, ry, rz], CommutesAt (cczP a b c) w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h <;> rw [h]
    · exact Wccz _ (xyz x (by simp))
    · exact Wccz _ (xyz y (by simp))
    · exact Wccz _ (xyz z (by simp))
    · exact Wccz _ (nabc _ (nD rx (by simp)))
    · exact Wccz _ (nabc _ (nD ry (by simp)))
    · exact Wccz _ (nabc _ (nD rz (by simp)))
  have hcl : c_eval (cleanCom rx ry rz) (conjBy (cczP a b c) ρ) = conjBy (cczP a b c) ρ :=
    cleanCom_id (suppAt_conjBy _ ((hxc rx (by simp)).proj false) (hρw rx (by simp)))
      (suppAt_conjBy _ ((hxc ry (by simp)).proj false) (hρw ry (by simp)))
      (suppAt_conjBy _ ((hxc rz (by simp)).proj false) (hρw rz (by simp)))
  rw [hcl, K15_eq a b c x y z hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz p,
    conjBy_smul, comm, conjBy_mul, recs_conj hrc, ← hτ, resetCom_conj hxc]


end FormalRV.QParamPPM.CczTeleport
