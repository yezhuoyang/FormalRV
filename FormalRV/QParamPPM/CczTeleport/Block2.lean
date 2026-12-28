import FormalRV.QParamPPM.CczTeleport.Capsule

/-!
# The `CZ` fix-up, joint quarter first

`czBlock2` is the fix-up in the order R1's fused-CX pattern reads once the target is in X: the
positive quarter on `Z_u Z_v` first, then the negative quarters on `Z_u` and on `Z_v`.  The three
rotations commute, so on a state clean on the gadgets' resources the block is again `CZ`
followed by the three gadgets' junk (`czBlock2_channel`).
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
open FormalRV.PauliRotation (rotOf rotOf_comm)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-- `cz(u, v)`, joint quarter first. -/
noncomputable def czBlock2 (dim M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ : Nat)
    (Fu Fv Fuv : BaseCom dim) : BaseCom dim :=
  Com.useq (quarterCommand dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩, ⟨v, .z⟩] Fuv)
    (Com.useq (Com.useq (quarterCommand dim A₂ M rr₂ p₂ q₂ [⟨u, .z⟩] Fu) Fu)
      (Com.useq (quarterCommand dim A₃ M rr₃ p₃ q₃ [⟨v, .z⟩] Fv) Fv))

private theorem paulis_z1' (u : Nat) : paulis dim [⟨u, .z⟩] = pad_u dim u σz := by
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

private theorem paulis_z2' (u v : Nat) :
    paulis dim [⟨u, .z⟩, ⟨v, .z⟩] = pad_u dim v σz * pad_u dim u σz := by
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

/-- **The reordered `CZ` block**: on a state clean on the three gadgets' resources, `CZ` and
then the three gadgets' junk. -/
theorem czBlock2_channel (M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ : Nat)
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
    c_eval (czBlock2 dim M u v A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ Fu Fv Fuv) σ =
      qrJunk dim A₃ rr₃ p₃ q₃ (qrJunk dim A₂ rr₂ p₂ q₂ (qrJunk dim A₁ rr₁ p₁ q₁
        (conjBy (czN u v) σ))) := by
  have hsu : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ u :=
    fun w hw ↦ (hsep w hw).1
  have hsv : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ v :=
    fun w hw ↦ (hsep w hw).2
  have cU : ∀ w, w ≠ u → CommutesAt (pad_u dim u σz) w := fun w hw ↦ pad_commutesAt (Ne.symm hw) _
  have cV : ∀ w, w ≠ v → CommutesAt (pad_u dim v σz) w := fun w hw ↦ pad_commutesAt (Ne.symm hw) _
  have c₁ : ∀ w, w ≠ u → w ≠ v →
      CommutesAt (rotOf (Real.pi / 4) (pad_u dim v σz * pad_u dim u σz)) w :=
    fun w hu' hv' ↦ ((cV w hv').mul (cU w hu')).rotOf _
  have c₂ : ∀ w, w ≠ u → CommutesAt (rotOf (-(Real.pi / 4)) (pad_u dim u σz)) w :=
    fun w hw ↦ (cU w hw).rotOf _
  have c₃ : ∀ w, w ≠ v → CommutesAt (rotOf (-(Real.pi / 4)) (pad_u dim v σz)) w :=
    fun w hw ↦ (cV w hw).rotOf _
  have hsepQ : ∀ (P : PauliProduct), (∀ f ∈ P, f.qubit = u ∨ f.qubit = v) →
      ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ∉ P.map PFactor.qubit := by
    intro P hP w hw hwP
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hwP
    rcases hP f hf with h | h
    · exact hsu _ hw h
    · exact hsv _ hw h
  have sA₂ : [A₂, M, rr₂, p₂, q₂] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
    simp [List.cons_subset]
  have sA₃ : [A₃, M, rr₃, p₃, q₃] ⊆ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M] := by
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
  have e₁ : ∀ τ, CleanOn dim [M, rr₁, p₁, q₁] τ →
      c_eval (quarterCommand dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩, ⟨v, .z⟩] Fuv) τ =
        qrJunk dim A₁ rr₁ p₁ q₁ (conjBy (rotOf (Real.pi / 4)
          (pad_u dim v σz * pad_u dim u σz)) τ) := by
    intro τ hτ
    have hP := hsepQ [⟨u, .z⟩, ⟨v, .z⟩] hPuv
    have := quarterCommand_channel dim A₁ M rr₁ p₁ q₁ [⟨u, .z⟩, ⟨v, .z⟩] h₁ (by simpa using huv)
      (by simp [hu, hv]) (hP A₁ (by simp)) (hP M (by simp)) (hP rr₁ (by simp)) (hP p₁ (by simp))
      (hP q₁ (by simp)) Fuv hFuv τ hτ
    rwa [paulis_z2'] at this
  have e₂ : ∀ τ, CleanOn dim [M, rr₂, p₂, q₂] τ →
      c_eval Fu (c_eval (quarterCommand dim A₂ M rr₂ p₂ q₂ [⟨u, .z⟩] Fu) τ) =
        qrJunk dim A₂ rr₂ p₂ q₂ (conjBy (rotOf (-(Real.pi / 4)) (pad_u dim u σz)) τ) := by
    intro τ hτ
    have := negativeQuarter_channel dim A₂ M rr₂ p₂ q₂ [⟨u, .z⟩] h₂ (by simp) (by simpa using hu)
      (fun w hw ↦ hsepQ [⟨u, .z⟩] hPu w (sA₂ hw)) Fu hFu τ hτ
    rwa [paulis_z1', c_eval_useq] at this
  have e₃ : ∀ τ, CleanOn dim [M, rr₃, p₃, q₃] τ →
      c_eval Fv (c_eval (quarterCommand dim A₃ M rr₃ p₃ q₃ [⟨v, .z⟩] Fv) τ) =
        qrJunk dim A₃ rr₃ p₃ q₃ (conjBy (rotOf (-(Real.pi / 4)) (pad_u dim v σz)) τ) := by
    intro τ hτ
    have := negativeQuarter_channel dim A₃ M rr₃ p₃ q₃ [⟨v, .z⟩] h₃ (by simp) (by simpa using hv)
      (fun w hw ↦ hsepQ [⟨v, .z⟩] hPv w (sA₃ hw)) Fv hFv τ hτ
    rwa [paulis_z1', c_eval_useq] at this
  -- the rotations commute, so their product is the `quarters_cz` product
  have czz : pad_u dim u σz * pad_u dim v σz = pad_u dim v σz * pad_u dim u σz :=
    pad_u_disjoint_comm' dim u v σz σz huv
  have hzz : pad_u dim v σz * pad_u dim u σz * pad_u dim u σz =
      pad_u dim u σz * (pad_u dim v σz * pad_u dim u σz) := by
    rw [← Matrix.mul_assoc, czz]
  have hzz' : pad_u dim v σz * pad_u dim u σz * pad_u dim v σz =
      pad_u dim v σz * (pad_u dim v σz * pad_u dim u σz) := by
    rw [Matrix.mul_assoc, czz]
  have hR := quarters_cz (tri_pad hu hv huv)
  have k₁ := rotOf_comm hzz (Real.pi / 4) (-(Real.pi / 4))
  have k₂ := rotOf_comm hzz' (Real.pi / 4) (-(Real.pi / 4))
  have k₃ : rotOf (-(Real.pi / 4)) (pad_u dim v σz) * rotOf (-(Real.pi / 4)) (pad_u dim u σz) =
      rotOf (-(Real.pi / 4)) (pad_u dim u σz) * rotOf (-(Real.pi / 4)) (pad_u dim v σz) :=
    rotOf_comm (pad_u_disjoint_comm' dim v u σz σz (Ne.symm huv)) _ _
  generalize rotOf (Real.pi / 4) (pad_u dim v σz * pad_u dim u σz) = R₁ at c₁ hR e₁ k₁ k₂
  generalize rotOf (-(Real.pi / 4)) (pad_u dim u σz) = R₂ at c₂ hR e₂ k₁ k₃
  generalize rotOf (-(Real.pi / 4)) (pad_u dim v σz) = R₃ at c₃ hR e₃ k₂ k₃
  have J₁ := localJ_qrJunk (dim := dim) A₁ rr₁ p₁ q₁
  have J₂ := localJ_qrJunk (dim := dim) A₂ rr₂ p₂ q₂
  generalize qrJunk dim A₁ rr₁ p₁ q₁ = G₁ at J₁ e₁ ⊢
  generalize qrJunk dim A₂ rr₂ p₂ q₂ = G₂ at J₂ e₂ ⊢
  simp only [czBlock2, c_eval_useq]
  rw [e₁ σ (fun w hw ↦ hσ w (s₃ hw))]
  have hc₂ : CleanOn dim [M, rr₂, p₂, q₂, rr₃, p₃, q₃] (G₁ (conjBy R₁ σ)) := by
    intro w hw
    exact J₁.supp (hf₂ w hw) false
      (suppAt_conjBy _ ((c₁ w (hsu w (s₈ (s₄ hw))) (hsv w (s₈ (s₄ hw)))).proj false) (hσ w (s₄ hw)))
  rw [e₂ _ (fun w hw ↦ hc₂ w (s₅ hw))]
  have hc₃ : CleanOn dim [M, rr₃, p₃, q₃] (G₂ (conjBy R₂ (G₁ (conjBy R₁ σ)))) := by
    intro w hw
    exact J₂.supp (hf₃ w hw) false
      (suppAt_conjBy _ ((c₂ w (hsu w (s₈ (s₄ (s₆ hw))))).proj false) (hc₂ w (s₆ hw)))
  rw [e₃ _ hc₃]
  have l₁ : ∀ w ∈ [A₁, rr₁, p₁, q₁], CommutesAt R₂ w := fun w hw ↦ c₂ w (hsu w (s₉ hw))
  have l₁' : ∀ w ∈ [A₁, rr₁, p₁, q₁], CommutesAt R₃ w := fun w hw ↦ c₃ w (hsv w (s₉ hw))
  have l₂' : ∀ w ∈ [A₂, rr₂, p₂, q₂], CommutesAt R₃ w := fun w hw ↦ c₃ w (hsv w (s₁₀ hw))
  rw [J₁.conj l₁, J₂.conj l₂', J₁.conj l₁', ← conjBy_mul, ← conjBy_mul]
  have hprod : R₃ * (R₂ * R₁) = R₁ * (R₃ * R₂) := by
    rw [← k₁, ← Matrix.mul_assoc, ← k₂, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hprod, hR, conjBy_smul, czPhase_norm, one_smul]

end FormalRV.QParamPPM.CczTeleport
