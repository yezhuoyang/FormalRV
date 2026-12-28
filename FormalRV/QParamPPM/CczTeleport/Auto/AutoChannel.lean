import FormalRV.QParamPPM.CczTeleport.Auto.AutoPrep

/-!
# The `|AutoCCZ>` template as a channel

`after_meas_gen`: `Capsule.after_meas` for any preparation operator acting within a wire set
(the S-CCZ statement is its case `prepP`).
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

/-- A branch's measurement operator after the preparation `K0`. -/
noncomputable def measKG (a b c x y z : Fin dim) (K0 : Square dim) (p : Idx) : Square dim :=
  projHalf (paulis dim [⟨z, .x⟩]) p.sz * (projHalf (paulis dim [⟨y, .x⟩]) p.sy *
    (projHalf (paulis dim [⟨x, .x⟩]) p.sx * (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) p.mc *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) p.mb *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) p.ma * K0)))))

/-- **The measurements, after any preparation** within the wires `D6`. -/
theorem after_meas_gen (a b c x y z : Fin dim) (M m₁ m₂ m₃ s₁ s₂ s₃ : Nat) (K0 : Square dim)
    (D6 : List Nat) (hin : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z] → (q : Nat) ∈ D6)
    (hWprep : Within D6 K0)
    (hax : a ≠ x) (hby : b ≠ y) (hcz : c ≠ z)
    (hM : M < dim)
    (hRD : ∀ r ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃], r ∉ D6)
    (hRM : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], r ≠ M)
    (τ : DensityMat dim) (hτM : SuppAt dim M false τ) :
    c_eval (measCom a b c x y z M m₁ m₂ m₃ s₁ s₂ s₃) (conjBy K0 τ) =
      ∑ p : Idx, conjBy (measKG a b c x y z K0 p) (recs m₁ m₂ m₃ s₁ s₂ s₃ p τ) := by
  have hWP : ∀ P : PauliProduct, (∀ f ∈ P, f.qubit ∈ D6) → Within (dim := dim) D6 (paulis dim P) :=
    fun P hP ↦ within_paulis P hP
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
  have W1 : ∀ b₁ : Bool, Within D6 (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * K0) :=
    fun b₁ ↦ (Within.projHalf' (hWP _ Pa) _).mul hWprep
  have W2 : ∀ b₁ b₂ : Bool, Within D6 (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
      (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * K0)) :=
    fun b₁ b₂ ↦ (Within.projHalf' (hWP _ Pb) _).mul (W1 b₁)
  have W3 : ∀ b₁ b₂ b₃ : Bool, Within D6 (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * K0))) :=
    fun b₁ b₂ b₃ ↦ (Within.projHalf' (hWP _ Pc) _).mul (W2 b₁ b₂)
  have W4 : ∀ b₁ b₂ b₃ b₄ : Bool, Within D6 (projHalf (paulis dim [⟨x, .x⟩]) b₄ *
      (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
        (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * K0)))) :=
    fun b₁ b₂ b₃ b₄ ↦ (Within.projHalf' (hWP _ Px) _).mul (W3 b₁ b₂ b₃)
  have W5 : ∀ b₁ b₂ b₃ b₄ b₅ : Bool, Within D6 (projHalf (paulis dim [⟨y, .x⟩]) b₅ *
      (projHalf (paulis dim [⟨x, .x⟩]) b₄ * (projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) b₃ *
        (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) b₂ *
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) b₁ * K0))))) :=
    fun b₁ b₂ b₃ b₄ b₅ ↦ (Within.projHalf' (hWP _ Py) _).mul (W4 b₁ b₂ b₃ b₄)
  simp only [measCom, c_eval_useq]
  rw [show conjBy (K0) τ = ∑ _u : Unit, conjBy (K0) τ by simp]
  rw [meas_step M m₁ [⟨a, .z⟩, ⟨x, .z⟩] hM (nd2 a x hax) (lt2 a x) (notP M hMD _ Pa)
    (notP m₁ hm₁ _ Pa) (hRM m₁ (by simp)) (fun _ : Unit ↦ K0) (fun _ ↦ τ) (fun _ ↦ hτM)
    (fun _ ↦ (hWprep M hMD).proj false) (fun _ ↦ hWprep m₁ hm₁) (hWP _ Pa m₁ hm₁)]
  rw [meas_step M m₂ [⟨b, .z⟩, ⟨y, .z⟩] hM (nd2 b y hby) (lt2 b y) (notP M hMD _ Pb)
    (notP m₂ hm₂ _ Pb) (hRM m₂ (by simp))
    (fun q : Unit × Bool ↦ projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.2 * K0)
    (fun q ↦ flip m₁ q.2 τ) (fun q ↦ flipM m₁ (hRM m₁ (by simp)) _ _ hτM)
    (fun q ↦ (W1 q.2 M hMD).proj false) (fun q ↦ W1 q.2 m₂ hm₂) (hWP _ Pb m₂ hm₂)]
  rw [meas_step M m₃ [⟨c, .z⟩, ⟨z, .z⟩] hM (nd2 c z hcz) (lt2 c z) (notP M hMD _ Pc)
    (notP m₃ hm₃ _ Pc) (hRM m₃ (by simp))
    (fun q : (Unit × Bool) × Bool ↦ projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.2 *
      (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.2 * K0))
    (fun q ↦ flip m₂ q.2 (flip m₁ q.1.2 τ))
    (fun q ↦ flipM m₂ (hRM m₂ (by simp)) _ _ (flipM m₁ (hRM m₁ (by simp)) _ _ hτM))
    (fun q ↦ (W2 q.1.2 q.2 M hMD).proj false) (fun q ↦ W2 q.1.2 q.2 m₃ hm₃) (hWP _ Pc m₃ hm₃)]
  rw [meas_step M s₁ [⟨x, .x⟩] hM (by simp) (lt1 x) (notP M hMD _ Px)
    (notP s₁ hs₁ _ Px) (hRM s₁ (by simp))
    (fun q : ((Unit × Bool) × Bool) × Bool ↦ projHalf (paulis dim [⟨c, .z⟩, ⟨z, .z⟩]) q.2 *
      (projHalf (paulis dim [⟨b, .z⟩, ⟨y, .z⟩]) q.1.2 *
        (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.2 * K0)))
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
          (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.1.2 * K0))))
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
            (projHalf (paulis dim [⟨a, .z⟩, ⟨x, .z⟩]) q.1.1.1.1.2 * K0)))))
    (fun q ↦ flip s₂ q.2 (flip s₁ q.1.2 (flip m₃ q.1.1.2 (flip m₂ q.1.1.1.2
      (flip m₁ q.1.1.1.1.2 τ)))))
    (fun q ↦ flipM s₂ (hRM s₂ (by simp)) _ _ (flipM s₁ (hRM s₁ (by simp)) _ _
      (flipM m₃ (hRM m₃ (by simp)) _ _ (flipM m₂ (hRM m₂ (by simp)) _ _
        (flipM m₁ (hRM m₁ (by simp)) _ _ hτM)))))
    (fun q ↦ (W5 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 M hMD).proj false)
    (fun q ↦ W5 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 s₃ hs₃) (hWP _ Pz s₃ hs₃)]
  rfl


/-! ## The preparation as commands -/

/-- One routing pair's gates: `H p; CNOT p q; H q; CNOT u p; CNOT v q`. -/
noncomputable def pairGates (p q u v : Fin dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H p)) (Com.useq (Com.embedU (BaseUCom.CNOT p q))
    (Com.useq (Com.embedU (BaseUCom.H q)) (Com.useq (Com.embedU (BaseUCom.CNOT u p))
      (Com.embedU (BaseUCom.CNOT v q)))))

/-- The `|AutoCCZ>` preparation's gates. -/
noncomputable def autoPrepCom (x y z p1 q1 p2 q2 p3 q3 : Fin dim) : BaseCom dim :=
  Com.useq (prepCom x y z) (Com.useq (pairGates p1 q1 y z)
    (Com.useq (pairGates p2 q2 x z) (pairGates p3 q3 x y)))

/-- The pair's gate operator. -/
noncomputable def pairG (p q u v : Fin dim) : Square dim :=
  uc_eval (BaseUCom.CNOT v q : BaseUCom dim) * (uc_eval (BaseUCom.CNOT u p : BaseUCom dim) *
    (uc_eval (BaseUCom.H q : BaseUCom dim) * (uc_eval (BaseUCom.CNOT p q : BaseUCom dim) *
      uc_eval (BaseUCom.H p : BaseUCom dim))))

theorem pairGates_eval (p q u v : Fin dim) (τ : DensityMat dim) :
    c_eval (pairGates p q u v) τ = conjBy (pairG p q u v) τ := by
  simp only [pairGates, pairG, c_eval_useq, c_eval_embedU_conj, conjBy_mul]

theorem within_cnot {S : List Nat} {u v : Nat} (hu : u ∈ S) (hv : v ∈ S) :
    Within (dim := dim) S (uc_eval (BaseUCom.CNOT u v : BaseUCom dim)) := by
  show Within S (pad_ctrl dim u v σx)
  unfold pad_ctrl
  exact (Within.pad hu _).add ((Within.pad hu _).mul (Within.pad hv _))

theorem within_pairG {S : List Nat} {p q u v : Fin dim} (hp : (p : Nat) ∈ S) (hq : (q : Nat) ∈ S)
    (hu : (u : Nat) ∈ S) (hv : (v : Nat) ∈ S) : Within S (pairG p q u v) := by
  unfold pairG
  simp only [uc_eval_H_pad]
  exact (within_cnot hv hq).mul ((within_cnot hu hp).mul ((Within.pad hq _).mul
    ((within_cnot hp hq).mul (Within.pad hp _))))

theorem swap_mul {A B : Square dim} (h : A * B = B * A) (R : Square dim) :
    A * (B * R) = B * (A * R) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- **The preparation's gates on a state clean on the nine sites** are the emitted preparation
operator `autoPrepP`. -/
theorem autoPrepCom_eval {x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (hd : [(x : Nat), y, z, p1, q1, p2, q2, p3, q3].Nodup) (τ : DensityMat dim)
    (hc : ∀ w : Fin dim, w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → SuppAt dim w false τ) :
    c_eval (autoPrepCom x y z p1 q1 p2 q2 p3 q3) τ =
    conjBy (autoPrepP x y z p1 q1 p2 q2 p3 q3) τ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩,
    ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd
  have fx : x ≠ y := fun h ↦ hxy (congrArg Fin.val h)
  have fxz : x ≠ z := fun h ↦ hxz (congrArg Fin.val h)
  have fyz : y ≠ z := fun h ↦ hyz (congrArg Fin.val h)
  simp only [autoPrepCom, c_eval_useq, pairGates_eval]
  rw [prepCom_eval τ (hc x (by simp)) (hc y (by simp)) (hc z (by simp))]
  simp only [← conjBy_mul]
  -- the six clean sites
  have hP : τ = conjBy (BaseUCom.proj p3 dim false * (BaseUCom.proj q3 dim false *
      (BaseUCom.proj p2 dim false * (BaseUCom.proj q2 dim false *
        (BaseUCom.proj p1 dim false * BaseUCom.proj q1 dim false))))) τ := by
    simp only [conjBy_mul]
    simp only [conjBy, BaseUCom.proj_conjTranspose]
    rw [suppAt_keep (hc q1 (by simp)), suppAt_keep (hc p1 (by simp)), suppAt_keep (hc q2 (by simp)),
      suppAt_keep (hc p2 (by simp)), suppAt_keep (hc q3 (by simp)), suppAt_keep (hc p3 (by simp))]
  conv_lhs => rw [hP]
  rw [← conjBy_mul]
  refine congrArg (fun M ↦ conjBy M τ) ?_
  -- each pair's projections pass the earlier gates
  have W0 : Within [(x : Nat), y, z] (prepP x y z) :=
    within_prepP (by simp) (by simp) (by simp) fx fxz fyz
  have W1 : Within [(p1 : Nat), q1, y, z] (pairG p1 q1 y z) := within_pairG (by simp) (by simp)
    (by simp) (by simp)
  have W2 : Within [(p2 : Nat), q2, x, z] (pairG p2 q2 x z) := within_pairG (by simp) (by simp)
    (by simp) (by simp)
  have c0 : ∀ w : Fin dim, (w : Nat) ∉ [(x : Nat), y, z] →
      prepP x y z * BaseUCom.proj w dim false = BaseUCom.proj w dim false * prepP x y z :=
    fun w hw ↦ (W0 w hw).proj false
  have c1 : ∀ w : Fin dim, (w : Nat) ∉ [(p1 : Nat), q1, y, z] →
      pairG p1 q1 y z * BaseUCom.proj w dim false = BaseUCom.proj w dim false * pairG p1 q1 y z :=
    fun w hw ↦ (W1 w hw).proj false
  have c2 : ∀ w : Fin dim, (w : Nat) ∉ [(p2 : Nat), q2, x, z] →
      pairG p2 q2 x z * BaseUCom.proj w dim false = BaseUCom.proj w dim false * pairG p2 q2 x z :=
    fun w hw ↦ (W2 w hw).proj false
  rw [show autoPrepP x y z p1 q1 p2 q2 p3 q3 = pairG p3 q3 x y * (BaseUCom.proj p3 dim false *
      (BaseUCom.proj q3 dim false * (pairG p2 q2 x z * (BaseUCom.proj p2 dim false *
        (BaseUCom.proj q2 dim false * (pairG p1 q1 y z * (BaseUCom.proj p1 dim false *
          (BaseUCom.proj q1 dim false * prepP x y z)))))))) by
    simp only [autoPrepP, pairPrepP, pairG, Matrix.mul_assoc]]
  have nc0p3 : (p3 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxp3), (Ne.symm hyp3), (Ne.symm hzp3)⟩
  have nc1p3 : (p3 : Nat) ∉ [(p1 : Nat), q1, y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp1p3), (Ne.symm hq1p3), (Ne.symm hyp3), (Ne.symm hzp3)⟩
  have nc2p3 : (p3 : Nat) ∉ [(p2 : Nat), q2, x, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp2p3), (Ne.symm hq2p3), (Ne.symm hxp3), (Ne.symm hzp3)⟩
  have nc0q3 : (q3 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxq3), (Ne.symm hyq3), (Ne.symm hzq3)⟩
  have nc1q3 : (q3 : Nat) ∉ [(p1 : Nat), q1, y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp1q3), (Ne.symm hq1q3), (Ne.symm hyq3), (Ne.symm hzq3)⟩
  have nc2q3 : (q3 : Nat) ∉ [(p2 : Nat), q2, x, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp2q3), (Ne.symm hq2q3), (Ne.symm hxq3), (Ne.symm hzq3)⟩
  have nc0p2 : (p2 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxp2), (Ne.symm hyp2), (Ne.symm hzp2)⟩
  have nc1p2 : (p2 : Nat) ∉ [(p1 : Nat), q1, y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp1p2), (Ne.symm hq1p2), (Ne.symm hyp2), (Ne.symm hzp2)⟩
  have nc0q2 : (q2 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxq2), (Ne.symm hyq2), (Ne.symm hzq2)⟩
  have nc1q2 : (q2 : Nat) ∉ [(p1 : Nat), q1, y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hp1q2), (Ne.symm hq1q2), (Ne.symm hyq2), (Ne.symm hzq2)⟩
  have nc0p1 : (p1 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxp1), (Ne.symm hyp1), (Ne.symm hzp1)⟩
  have nc0q1 : (q1 : Nat) ∉ [(x : Nat), y, z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(Ne.symm hxq1), (Ne.symm hyq1), (Ne.symm hzq1)⟩
  simp only [Matrix.mul_assoc]
  rw [show BaseUCom.proj (p1 : Nat) dim false * BaseUCom.proj (q1 : Nat) dim false =
      BaseUCom.proj (p1 : Nat) dim false * (BaseUCom.proj (q1 : Nat) dim false * 1) by
    rw [Matrix.mul_one]]
  rw [swap_mul (c0 p3 nc0p3) _,
    swap_mul (c1 p3 nc1p3) _,
    swap_mul (c2 p3 nc2p3) _,
    swap_mul (c0 q3 nc0q3) _,
    swap_mul (c1 q3 nc1q3) _,
    swap_mul (c2 q3 nc2q3) _,
    swap_mul (c0 p2 nc0p2) _,
    swap_mul (c1 p2 nc1p2) _,
    swap_mul (c0 q2 nc0q2) _,
    swap_mul (c1 q2 nc1q2) _,
    swap_mul (c0 p1 nc0p1) _,
    swap_mul (c0 q1 nc0q1) _, Matrix.mul_one]

/-- The `|AutoCCZ>` preparation acts within its nine sites. -/
theorem within_autoPrepP {S : List Nat} {x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (hS : ∀ w : Fin dim, w ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → (w : Nat) ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Within S (autoPrepP x y z p1 q1 p2 q2 p3 q3) := by
  have pp : ∀ (p q u v : Fin dim) (M : Square dim), (p : Nat) ∈ S → (q : Nat) ∈ S → (u : Nat) ∈ S →
      (v : Nat) ∈ S → Within S M → Within S (pairPrepP p q u v M) := by
    intro p q u v M hp hq hu hv hM
    unfold pairPrepP
    simp only [uc_eval_H_pad]
    exact (within_cnot hv hq).mul ((within_cnot hu hp).mul ((Within.pad hq _).mul
      ((within_cnot hp hq).mul ((Within.pad hp _).mul ((Within.proj hp _).mul
        ((Within.proj hq _).mul hM))))))
  unfold autoPrepP
  exact pp _ _ _ _ _ (hS p3 (by simp)) (hS q3 (by simp)) (hS x (by simp)) (hS y (by simp))
    (pp _ _ _ _ _ (hS p2 (by simp)) (hS q2 (by simp)) (hS x (by simp)) (hS z (by simp))
      (pp _ _ _ _ _ (hS p1 (by simp)) (hS q1 (by simp)) (hS y (by simp)) (hS z (by simp))
        (within_prepP (hS x (by simp)) (hS y (by simp)) (hS z (by simp)) hxy hxz hyz)))

end FormalRV.QParamPPM.CczTeleport
