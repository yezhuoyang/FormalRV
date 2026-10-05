import FormalRV.QParamPPM.CczTeleport.BranchSteps

/-!
# The `CZ` fix-up: three quarter gadgets

The template's `cz(u, v)` is a negative quarter on `Z_u`, a negative quarter on `Z_v` and a
positive quarter on `Z_u Z_v`, each its own gadget with fresh resources.  Their rotations multiply
to `e^{iπ/4} · CZ` (`quarters_cz`), so on a state clean on the three gadgets' resources the block
is `CZ` followed by the three gadgets' junk (`czBlock_channel`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.GenericTProduction
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (rotOf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-! ## The rotations -/

theorem rotOf_eig (θ : ℝ) (P : Square dim) :
    rotOf θ P = ((Real.cos θ : ℂ) - Real.sin θ * Complex.I) • eigP P +
      ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) • eigM P := by
  simp only [rotOf, eigP, eigM, smul_smul]
  module

theorem eig_diag3 {A B C : Square dim} (h : Tri A B C) {P : Square dim}
    {p : Bool → Bool → Bool → Bool} (hP : P = diag3 A B C (fun a b c ↦ sgn (p a b c))) (α β : ℂ) :
    α • eigP P + β • eigM P = diag3 A B C (fun a b c ↦ if p a b c then β else α) := by
  rw [eigP_diag3 h hP, eigM_diag3 h hP, diag3_smul, diag3_smul, diag3_add]
  exact diag3_congr fun a b c ↦ by cases p a b c <;> simp

/-- The phase of the three quarters. -/
noncomputable def czPhase : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)

theorem czPhase_norm : czPhase * star czPhase = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [czPhase, star_mul', Complex.star_def, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I]
  have : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [h2]
    rw [this]; push_cast; ring
  calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + -Complex.I))
      = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
          ((1 + Complex.I) * (1 + -Complex.I)) := by ring
    _ = 1 := by rw [this]; ring_nf; rw [Complex.I_sq]; ring

/-- ★ **The three quarters are `CZ`**, up to the phase `e^{iπ/4}`. -/
theorem quarters_cz {A B : Square dim} (h : Tri A B 1) :
    rotOf (Real.pi / 4) (B * A) * (rotOf (-(Real.pi / 4)) B * rotOf (-(Real.pi / 4)) A) =
      czPhase • (eigP A + eigM A * B) := by
  have hA : A = diag3 A B 1 (fun a _ _ ↦ sgn a) := A_diag3
  have hB : B = diag3 A B 1 (fun _ b _ ↦ sgn b) := B_diag3 h
  have hBA : B * A = diag3 A B 1 (fun a b _ ↦ sgn (xor a b)) := by
    have e : B * A = diag3 A B 1 (fun _ b _ ↦ sgn b) * diag3 A B 1 (fun a _ _ ↦ sgn a) := by
      rw [← hA, ← hB]
    rw [e, diag3_mul h]
    exact diag3_congr fun a b c ↦ by cases a <;> cases b <;> simp [sgn]
  have hcz := (cz_diag3 h).1
  rw [rotOf_eig, rotOf_eig, rotOf_eig, eig_diag3 h hBA, eig_diag3 h hB, eig_diag3 h hA, hcz,
    diag3_mul h, diag3_mul h, diag3_smul]
  refine diag3_congr fun a b c ↦ ?_
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Real.cos_neg, Real.sin_neg, hc, hs, czPhase]
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hs3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, h2]
  cases a <;> cases b <;> simp <;> ring_nf <;> simp only [Complex.I_sq, hI3, h2, hs3] <;> ring_nf

/-! ## The block -/

/-- `cz(u, v)` as the template emits it: three quarter gadgets. -/
noncomputable def czBlock (dim M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ : Nat)
    (Fu Fv Fuv : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (quarterCommand dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩] Fu) Fu)
    (Com.useq (Com.useq (quarterCommand dim A₂ M rr₂ p₂ q₂ [⟨v, .z⟩] Fv) Fv)
      (quarterCommand dim A₃ M rr₃ p₃ q₃ [⟨u, .z⟩, ⟨v, .z⟩] Fuv))

/-- The padded `CZ` on two wires. -/
noncomputable abbrev czN (u v : Nat) : Square dim :=
  eigP (pad_u dim u σz) + eigM (pad_u dim u σz) * pad_u dim v σz

theorem pad_z_sq {u : Nat} (hu : u < dim) : pad_u dim u σz * pad_u dim u σz = 1 := by
  rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hu]

theorem tri_pad {u v : Nat} (hu : u < dim) (hv : v < dim) (huv : u ≠ v) :
    Tri (pad_u dim u σz) (pad_u dim v σz) 1 :=
  ⟨pad_z_sq hu, pad_z_sq hv, by simp, pad_u_disjoint_comm' dim v u σz σz (Ne.symm huv),
    by simp, by simp⟩

private theorem paulis_z1 (u : Nat) : paulis dim [⟨u, .z⟩] = pad_u dim u σz := by
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

private theorem paulis_z2 (u v : Nat) :
    paulis dim [⟨u, .z⟩, ⟨v, .z⟩] = pad_u dim v σz * pad_u dim u σz := by
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

/-- ★ **The `CZ` block**: on a state clean on the three gadgets' resources, `CZ` and then the
three gadgets' junk. -/
theorem czBlock_channel (M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ : Nat)
    (hu : u < dim) (hv : v < dim) (huv : u ≠ v)
    (h₁ : Resources dim A₁ M rr₁ p₁ q₁) (h₂ : Resources dim A₂ M rr₂ p₂ q₂)
    (h₃ : Resources dim A₃ M rr₃ p₃ q₃)
    (hsep : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ u ∧ w ≠ v)
    (hf₂ : ∀ w ∈ [M, rr₂, p₂, q₂, rr₃, p₃, q₃], w ∉ [A₁, rr₁, p₁, q₁])
    (hf₃ : ∀ w ∈ [M, rr₃, p₃, q₃], w ∉ [A₂, rr₂, p₂, q₂])
    (Fu Fv Fuv : BaseCom dim)
    (hFu : ∀ ρ, c_eval Fu ρ = conjBy (paulis dim [⟨u, .z⟩]) ρ)
    (hFv : ∀ ρ, c_eval Fv ρ = conjBy (paulis dim [⟨v, .z⟩]) ρ)
    (hFuv : ∀ ρ, c_eval Fuv ρ = conjBy (paulis dim [⟨u, .z⟩, ⟨v, .z⟩]) ρ)
    (σ : DensityMat dim) (hσ : CleanOn dim [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] σ) :
    c_eval (czBlock dim M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ Fu Fv Fuv) σ =
      qrJunk dim A₃ rr₃ p₃ q₃ (qrJunk dim A₂ rr₂ p₂ q₂ (qrJunk dim A₁ rr₁ p₁ q₁
        (conjBy (czN u v) σ))) := by
  have hsu : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ u :=
    fun w hw ↦ (hsep w hw).1
  have hsv : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ v :=
    fun w hw ↦ (hsep w hw).2
  -- the three rotations commute with every operator on a resource wire
  have cU : ∀ w, w ≠ u → CommutesAt (pad_u dim u σz) w := fun w hw ↦ pad_commutesAt (Ne.symm hw) _
  have cV : ∀ w, w ≠ v → CommutesAt (pad_u dim v σz) w := fun w hw ↦ pad_commutesAt (Ne.symm hw) _
  have c₁ : ∀ w, w ≠ u → CommutesAt (rotOf (-(Real.pi / 4)) (pad_u dim u σz)) w :=
    fun w hw ↦ (cU w hw).rotOf _
  have c₂ : ∀ w, w ≠ v → CommutesAt (rotOf (-(Real.pi / 4)) (pad_u dim v σz)) w :=
    fun w hw ↦ (cV w hw).rotOf _
  have c₃ : ∀ w, w ≠ u → w ≠ v →
      CommutesAt (rotOf (Real.pi / 4) (pad_u dim v σz * pad_u dim u σz)) w :=
    fun w hu' hv' ↦ ((cV w hv').mul (cU w hu')).rotOf _
  have hsepQ : ∀ (P : PauliProduct), (∀ f ∈ P, f.qubit = u ∨ f.qubit = v) →
      ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ∉ P.map PFactor.qubit := by
    intro P hP w hw hwP
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hwP
    rcases hP f hf with h | h
    · exact hsu _ hw h
    · exact hsv _ hw h
  have s₁ : [A₁, M, rr₁, p₁, q₁] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
    simp [List.cons_subset]
  have s₂ : [A₂, M, rr₂, p₂, q₂] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
    simp [List.cons_subset]
  have s₃ : [M, rr₁, p₁, q₁] ⊆ [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] := by
    simp [List.cons_subset]
  have s₄ : [M, rr₂, p₂, q₂, rr₃, p₃, q₃] ⊆ [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] := by
    simp [List.cons_subset]
  have s₅ : [M, rr₂, p₂, q₂] ⊆ [M, rr₂, p₂, q₂, rr₃, p₃, q₃] := by simp [List.cons_subset]
  have s₆ : [M, rr₃, p₃, q₃] ⊆ [M, rr₂, p₂, q₂, rr₃, p₃, q₃] := by simp [List.cons_subset]
  have s₈ : [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] ⊆
      [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by simp [List.cons_subset]
  have s₉ : [A₁, rr₁, p₁, q₁] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
    simp [List.cons_subset]
  have s₁₀ : [A₂, rr₂, p₂, q₂] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
    simp [List.cons_subset]
  have hPu : ∀ f ∈ ([⟨u, .z⟩] : PauliProduct), f.qubit = u ∨ f.qubit = v := by
    intro f hf; rw [List.mem_singleton] at hf; subst hf; exact Or.inl rfl
  have hPv : ∀ f ∈ ([⟨v, .z⟩] : PauliProduct), f.qubit = u ∨ f.qubit = v := by
    intro f hf; rw [List.mem_singleton] at hf; subst hf; exact Or.inr rfl
  have hPuv : ∀ f ∈ ([⟨u, .z⟩, ⟨v, .z⟩] : PauliProduct), f.qubit = u ∨ f.qubit = v := by
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst h; exact Or.inl rfl
    · rw [List.mem_singleton] at h; subst h; exact Or.inr rfl
  -- the three gadgets, each on any state clean on its own resources
  have e₁ : ∀ τ, CleanOn dim [M, rr₁, p₁, q₁] τ →
      c_eval Fu (c_eval (quarterCommand dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩] Fu) τ) =
        qrJunk dim A₁ rr₁ p₁ q₁ (conjBy (rotOf (-(Real.pi / 4)) (pad_u dim u σz)) τ) := by
    intro τ hτ
    have := negativeQuarter_channel dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩] h₁ (by simp) (by simpa using hu)
      (fun w hw ↦ hsepQ [⟨u, .z⟩] hPu w (s₁ hw)) Fu hFu τ hτ
    rwa [paulis_z1, c_eval_useq_rw] at this
  have e₂ : ∀ τ, CleanOn dim [M, rr₂, p₂, q₂] τ →
      c_eval Fv (c_eval (quarterCommand dim A₂ M rr₂ p₂ q₂ [⟨v, .z⟩] Fv) τ) =
        qrJunk dim A₂ rr₂ p₂ q₂ (conjBy (rotOf (-(Real.pi / 4)) (pad_u dim v σz)) τ) := by
    intro τ hτ
    have := negativeQuarter_channel dim A₂ M rr₂ p₂ q₂ [⟨v, .z⟩] h₂ (by simp) (by simpa using hv)
      (fun w hw ↦ hsepQ [⟨v, .z⟩] hPv w (s₂ hw)) Fv hFv τ hτ
    rwa [paulis_z1, c_eval_useq_rw] at this
  have e₃ : ∀ τ, CleanOn dim [M, rr₃, p₃, q₃] τ →
      c_eval (quarterCommand dim A₃ M rr₃ p₃ q₃ [⟨u, .z⟩, ⟨v, .z⟩] Fuv) τ =
        qrJunk dim A₃ rr₃ p₃ q₃ (conjBy (rotOf (Real.pi / 4)
          (pad_u dim v σz * pad_u dim u σz)) τ) := by
    intro τ hτ
    have hP := hsepQ [⟨u, .z⟩, ⟨v, .z⟩] hPuv
    have := quarterCommand_channel dim A₃ M rr₃ p₃ q₃ [⟨u, .z⟩, ⟨v, .z⟩] h₃ (by simpa using huv)
      (by simp [hu, hv]) (hP A₃ (by simp)) (hP M (by simp)) (hP rr₃ (by simp)) (hP p₃ (by simp))
      (hP q₃ (by simp)) Fuv hFuv τ hτ
    rwa [paulis_z2] at this
  have hR := quarters_cz (tri_pad hu hv huv)
  generalize rotOf (-(Real.pi / 4)) (pad_u dim u σz) = R₁ at c₁ hR e₁
  generalize rotOf (-(Real.pi / 4)) (pad_u dim v σz) = R₂ at c₂ hR e₂
  generalize rotOf (Real.pi / 4) (pad_u dim v σz * pad_u dim u σz) = R₃ at c₃ hR e₃
  have J₁ := localJ_qrJunk (dim := dim) A₁ rr₁ p₁ q₁
  have J₂ := localJ_qrJunk (dim := dim) A₂ rr₂ p₂ q₂
  generalize qrJunk dim A₁ rr₁ p₁ q₁ = G₁ at J₁ e₁ ⊢
  generalize qrJunk dim A₂ rr₂ p₂ q₂ = G₂ at J₂ e₂ ⊢
  simp only [czBlock, c_eval_useq_rw]
  rw [e₁ σ (fun w hw ↦ hσ w (s₃ hw))]
  have hc₂ : CleanOn dim [M, rr₂, p₂, q₂, rr₃, p₃, q₃] (G₁ (conjBy R₁ σ)) := by
    intro w hw
    exact J₁.supp (hf₂ w hw) false
      (suppAt_conjBy _ ((c₁ w (hsu w (s₈ (s₄ hw)))).proj false) (hσ w (s₄ hw)))
  rw [e₂ _ (fun w hw ↦ hc₂ w (s₅ hw))]
  have hc₃ : CleanOn dim [M, rr₃, p₃, q₃] (G₂ (conjBy R₂ (G₁ (conjBy R₁ σ)))) := by
    intro w hw
    exact J₂.supp (hf₃ w hw) false
      (suppAt_conjBy _ ((c₂ w (hsv w (s₈ (s₄ (s₆ hw))))).proj false) (hc₂ w (s₆ hw)))
  rw [e₃ _ hc₃]
  have l₁ : ∀ w ∈ [A₁, rr₁, p₁, q₁], CommutesAt R₂ w := fun w hw ↦ c₂ w (hsv w (s₉ hw))
  have l₁' : ∀ w ∈ [A₁, rr₁, p₁, q₁], CommutesAt R₃ w := fun w hw ↦
    c₃ w (hsu w (s₉ hw)) (hsv w (s₉ hw))
  have l₂' : ∀ w ∈ [A₂, rr₂, p₂, q₂], CommutesAt R₃ w := fun w hw ↦
    c₃ w (hsu w (s₁₀ hw)) (hsv w (s₁₀ hw))
  rw [J₁.conj l₁, J₂.conj l₂', J₁.conj l₁', ← conjBy_mul, ← conjBy_mul, Matrix.mul_assoc, hR, conjBy_smul,
    czPhase_norm, one_smul]

end FormalRV.QParamPPM.CczTeleport
