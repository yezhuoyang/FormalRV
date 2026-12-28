import FormalRV.QParamPPM.CczTeleport.Prep

/-!
# One branch of the `|CCZ⟩` template, as an operator

On one branch (the surgeries' outcomes `ma mb mc`, the readouts' `sx sy sz`), the template's
operator on the clean ancilla sites is `CCZ` on the data times an operator on the ancillas alone,
scaled (`branch_wire`).  Its padded form (`branch_pad`) is the same statement under the bit
reversal.

* `prep_eq_insert`: the emitted preparation on clean sites is `insertOp` of `|CCZ⟩`;
* `branch_wire`: `ccz_teleport`, then `fixups_shift`;
* `rv_*`: the bit reversal through the operators of the statement.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.Framework.EightTToCCZ (cczPhase)
open FormalRV.Compile.PreparationExecution (ket)
open FormalRV.PauliRotation (projHalf)

variable {n : Nat}

/-- The emitted preparation on the clean projector of the three sites. -/
noncomputable def prepW (x y z : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n z hMatrix * (ccxW x y z * (wireOp n y hMatrix * (wireOp n x hMatrix *
    (wireOp n x proj0 * (wireOp n y proj0 * wireOp n z proj0)))))

theorem prep_eq_insert {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    prepW x y z = insertOp n ![x, y, z] (fun p ↦ ket .cczState (bits.symm p)) := by
  have hW : Function.Injective ![x, y, z] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [prepW, prep_insert hxy hxz hyz, insertOp_ccz hW]
  rfl

/-- The fix-up of one surgery outcome, as `CczAlgebra` states it. -/
noncomputable abbrev czW (u v : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  eigP (zW u) + eigM (zW u) * zW v

private theorem mul6_assoc (F₁ F₂ F₃ F₄ F₅ F₆ S X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    F₁ * (F₂ * (F₃ * (F₄ * (F₅ * (F₆ * (S * X)))))) = (F₁ * (F₂ * (F₃ * (F₄ * (F₅ * (F₆ * S)))))) *
    X := by
  simp only [Matrix.mul_assoc]

/-- **One branch of the template**: fix-ups, frames, readouts, surgeries and the preparation on
the clean sites are `CCZ` on the data times the ancillas' readout states, scaled. -/
theorem branch_wire {a b c x y z : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (ma mb mc sx sy sz : Bool) :
    (if mb && mc then zW a else 1) * ((if ma && mc then zW b else 1) *
      ((if ma && mb then zW c else 1) * ((if mc then czW a b else 1) *
        ((if mb then czW a c else 1) * ((if ma then czW b c else 1) *
          ((zIf c sz * (zIf b sy * zIf a sx)) *
            (xR z sz * (xR y sy * (xR x sx * (zzR c z mc * (zzR b y mb * (zzR a x ma *
              prepW x y z)))))))))))) =
      ((if ma && mb && mc then -1 else 1 : ℂ) *
        (((Real.sqrt 8 : ℂ))⁻¹ * (kap sx ma * kap sy mb * kap sz mc))) •
        (ccz3 (zW a) (zW b) (zW c) * (xD x sx * (xD y sy * xD z sz))) := by
  have hW : Function.Injective ![x, y, z] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [prep_eq_insert hxy hxz hyz,
    ccz_teleport a b c x y z hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz hW
      rfl rfl rfl ma mb mc sx sy sz]
  have hfx := fixups_shift (zW_tri hab hac hbc) ma mb mc
  simp only [Matrix.mul_smul, czW]
  rw [mul6_assoc, hfx, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-! ## The padded form -/

theorem pad_comm {a b : Fin n} (hab : a ≠ b) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u n a A * pad_u n b B = pad_u n b B * pad_u n a A := by
  rw [← rv_wireOp, ← rv_wireOp, ← rv_mul, ← rv_mul, wireOp_comm hab]

theorem rv_projHalf (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool) :
    rv n (projHalf M b) = projHalf (rv n M) b := by
  simp only [projHalf, rv_smul, rv_add, rv_one]

theorem rv_eigP (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (eigP M) = eigP (rv n M) := by
  simp only [eigP, rv_smul, rv_add, rv_one]

theorem rv_eigM (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (eigM M) = eigM (rv n M) := by
  simp only [eigM, rv_smul, rv_sub, rv_one]

theorem rv_eproj (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool) :
    rv n (eproj M b) = eproj (rv n M) b := by
  cases b <;> simp only [eproj, Bool.false_eq_true, ite_false, ite_true, rv_eigP, rv_eigM]

theorem rv_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rv n (∑ i ∈ s, f i) = ∑ i ∈ s, rv n (f i) := by
  simp only [rv, Finset.mul_sum, Finset.sum_mul]

theorem rv_diag3 (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (f : Bool → Bool → Bool → ℂ) :
    rv n (diag3 A B C f) = diag3 (rv n A) (rv n B) (rv n C) f := by
  simp only [diag3, E3, rv_sum, rv_smul, rv_mul, rv_eproj]

theorem rv_ite (p : Prop) [Decidable p] (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rv n (if p then A else 1) = if p then rv n A else 1 := by
  split_ifs <;> simp only [rv_one]

private theorem pauliZ_toMatrix : (FormalRV.BQCode.Pauli.Z).toMatrix = σz := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem pauliX_toMatrix : (FormalRV.BQCode.Pauli.X).toMatrix = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem rv_zW (w : Fin n) : rv n (zW w) = pad_u n w σz := by
  rw [zW, rv_wireOp, pauliZ_toMatrix]

theorem rv_xR (w : Fin n) (s : Bool) : rv n (xR w s) = projHalf (pad_u n w σx) s := by
  rw [xR, rv_projHalf, rv_wireOp, pauliX_toMatrix]

theorem rv_zzR (d w : Fin n) (m : Bool) :
    rv n (zzR d w m) = projHalf (pad_u n d σz * pad_u n w σz) m := by
  rw [zzR, rv_projHalf, rv_mul, rv_zW, rv_zW]

theorem rv_zIf (d : Fin n) (s : Bool) : rv n (zIf d s) = if s then pad_u n d σz else 1 := by
  rw [zIf, rv_ite, rv_zW]

theorem rv_xD (w : Fin n) (s : Bool) :
    rv n (xD w s) = pad_u n w (FormalRV.Compile.Passes.Fusion.col 1 (if s then -1 else 1)) := by
  rw [xD, rv_wireOp]

/-- `CCZ` on three padded `Z`s. -/
noncomputable abbrev cczP (a b c : Fin n) : Square n :=
  ccz3 (pad_u n a σz) (pad_u n b σz) (pad_u n c σz)

/-- The padded `CZ` fix-up. -/
noncomputable abbrev czP (u v : Fin n) : Square n :=
  eigP (pad_u n u σz) + eigM (pad_u n u σz) * pad_u n v σz

theorem rv_czW (u v : Fin n) : rv n (czW u v) = czP u v := by
  simp only [czW, czP, rv_add, rv_mul, rv_eigP, rv_eigM, rv_zW]

/-- The emitted preparation: `H x; H y; CCX x y z; H z`, on the clean projector. -/
noncomputable def prepP (x y z : Fin n) : Square n :=
  uc_eval (BaseUCom.H z : BaseUCom n) * (uc_eval (BaseUCom.CCX x y z : BaseUCom n) *
    (uc_eval (BaseUCom.H y : BaseUCom n) * (uc_eval (BaseUCom.H x : BaseUCom n) *
      (BaseUCom.proj x n false * (BaseUCom.proj y n false * BaseUCom.proj z n false)))))

theorem rv_prepW {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    rv n (prepW x y z) = prepP x y z := by
  have hH : ∀ w : Fin n, rv n (wireOp n w hMatrix) = uc_eval (BaseUCom.H w : BaseUCom n) := by
    intro w
    rw [rv_wireOp]
    show _ = pad_u n w (rotation (Real.pi / 2) 0 Real.pi)
    rw [rotation_H]
  have hP : ∀ w : Fin n, rv n (wireOp n w proj0) = BaseUCom.proj w n false := by
    intro w; rw [rv_wireOp]; rfl
  simp only [prepW, prepP, rv_mul, hH, hP, rv_ccxW hxy hxz hyz]

/-- **One branch of the template, padded.** -/
theorem branch_pad {a b c x y z : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (ma mb mc sx sy sz : Bool) :
    (if mb && mc then pad_u n a σz else 1) * ((if ma && mc then pad_u n b σz else 1) *
      ((if ma && mb then pad_u n c σz else 1) * ((if mc then czP a b else 1) *
        ((if mb then czP a c else 1) * ((if ma then czP b c else 1) *
          (((if sz then pad_u n c σz else 1) * ((if sy then pad_u n b σz else 1) *
              (if sx then pad_u n a σz else 1))) *
            (projHalf (pad_u n z σx) sz * (projHalf (pad_u n y σx) sy *
              (projHalf (pad_u n x σx) sx * (projHalf (pad_u n c σz * pad_u n z σz) mc *
                (projHalf (pad_u n b σz * pad_u n y σz) mb *
                  (projHalf (pad_u n a σz * pad_u n x σz) ma * prepP x y z)))))))))))) =
      ((if ma && mb && mc then -1 else 1 : ℂ) *
        (((Real.sqrt 8 : ℂ))⁻¹ * (kap sx ma * kap sy mb * kap sz mc))) •
        (cczP a b c * (pad_u n x (FormalRV.Compile.Passes.Fusion.col 1 (if sx then -1 else 1)) *
          (pad_u n y (FormalRV.Compile.Passes.Fusion.col 1 (if sy then -1 else 1)) *
            pad_u n z (FormalRV.Compile.Passes.Fusion.col 1 (if sz then -1 else 1))))) := by
  have h := congrArg (rv n) (branch_wire hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz
    hyz ma mb mc sx sy sz)
  simp only [rv_mul, rv_smul, rv_ite, rv_zW, rv_czW, rv_xR, rv_zzR, rv_prepW hxy hxz hyz,
    rv_xD, ccz3, rv_diag3] at h
  exact h

end FormalRV.QParamPPM.CczTeleport
