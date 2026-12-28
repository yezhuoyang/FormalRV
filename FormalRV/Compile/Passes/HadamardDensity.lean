import FormalRV.Compile.Passes.HadamardGadget

/-!
# The `H` gadget on densities (`fuse-h`)

`had_op` (`HadamardGadget`) on the register gives the gadget's sixteen branches on densities:
`1/32 · √2H_q (|e⟩⟨e|_x ⊗ reset ρ) √2H_q†` (`had_density`), and in the nested form the target
semantics produces, one conjugation per statement (`had_gate_density`).  `injections_hX`: ppmc's
`H` with its quarters on `X`, `Z`, `X` is the same operator as on `Z`, `X`, `Z`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix FormalRV.Compile.Passes.WireView
open FormalRV.PauliRotation (projHalf)

variable {n : Nat}

/-- The branch `a b c e` of the `H` gadget, as one operator. -/
noncomputable def hadK (y x : Fin n) (a b c e : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (if xor b c then wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix else 1) *
    ((if xor a e then wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix else 1) *
      (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
        (projHalf (wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix *
            wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) c *
          ((if b then wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix else 1) *
            (projHalf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) b *
              projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix *
                wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a)))))

theorem hadK_col {y x : Fin n} (hyx : y ≠ x) (a b c e : Bool) :
    hadK y x a b c e * wireOp n x (col 1 1) =
      (if c && xor a e then -1 / 4 else 1 / 4 : ℂ) • (wireOp n y hMat * wireOp n x (ecol e)) := by
  simp only [hadK, Matrix.mul_assoc]
  exact had_op hyx a b c e

theorem hadAmp_norm (a c e : Bool) :
    (if c && xor a e then -1 / 4 else 1 / 4 : ℂ) * star (if c && xor a e then -1 / 4 else 1 / 4 : ℂ)
      = 1 / 16 := by
  split <;> simp <;> norm_num

/-- **The `H` gadget on densities**: on every branch, `1/32 · √2H_y (|e⟩⟨e|_x ⊗ reset ρ) √2H_y†`. -/
theorem had_density {y x : Fin n} (hyx : y ≠ x) (W : Fin 1 → Fin n) (hW : W 0 = x)
    (a b c e : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    hadK y x a b c e * prepW n W plusKet ρ * (hadK y x a b c e)ᴴ =
      (1 / 32 : ℂ) • (wireOp n y hMat *
        (wireOp n x (ecol e) * reset0 n x ρ * (wireOp n x (ecol e))ᴴ) * (wireOp n y hMat)ᴴ) := by
  set K := hadK y x a b c e
  have hprep : prepW n W plusKet ρ =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
        (wireOp n x (col 1 1) * reset0 n x ρ * (wireOp n x (col 1 1))ᴴ) := by
    rw [prepW, insertOp_one, resets_one, hW,
      show col (plusKet fun _ ↦ 0) (plusKet fun _ ↦ 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • col 1 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [col, plusKet],
      wireOp_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  have hKW : K * prepW n W plusKet ρ * Kᴴ =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
        ((K * wireOp n x (col 1 1)) * reset0 n x ρ * (K * wireOp n x (col 1 1))ᴴ) := by
    rw [hprep]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hKW, hadK_col hyx]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  congr 1
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) = 1 / 2 := by
    rw [show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2, mul_comm (star _), hadAmp_norm]
  norm_num

/-! ### The nested form -/

/-- Conjugation by `K`. -/
noncomputable def cj (K ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := K * ρ * Kᴴ

theorem cj_cj (A B ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : cj A (cj B ρ) = cj (A * B) ρ := by
  simp only [cj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem frameIf_cj (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : frameIf P b ρ = cj (if b then P else 1) ρ := by
  cases b <;> simp [frameIf, cj]

theorem projHalf_cj {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : Mᴴ = M) (b : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    projHalf M b * ρ * projHalf M b = cj (projHalf M b) ρ := by
  rw [cj, projHalf_conjTranspose hM]

theorem ite_mul_ite {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : P * P = 1) (b c : Bool)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (if c then P else 1) * ((if b then P else 1) * M) = (if xor b c then P else 1) * M := by
  cases b <;> cases c <;> simp [← Matrix.mul_assoc, hP]

theorem pair_herm {y x : Fin n} (hyx : y ≠ x) (U V : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ = U)
    (hV : Vᴴ = V) : (wireOp n y U * wireOp n x V)ᴴ = wireOp n y U * wireOp n x V := by
  rw [Matrix.conjTranspose_mul, wireOp_conjTranspose, wireOp_conjTranspose, hU, hV,
    WireView.wireOp_comm (Ne.symm hyx)]

theorem pauliZ_herm2 : ((FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
    (FormalRV.BQCode.Pauli.Z).toMatrix := by
  rw [pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliX_herm2 : ((FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
    (FormalRV.BQCode.Pauli.X).toMatrix := by
  rw [pauliX_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **The `H` gadget as the target runs it**: `|+⟩_x`, the surgeries of `X_q Z_x` (`a`) and `Z_q`
(`b`), the frame `X_q^b`, the surgery of `X_x X_q` (`c`), the readout of `Z_x` (`e`), then the
frames `X_q^a`, `X_q^e`, `Z_q^b`, `Z_q^c`, each a conjugation: `1/32 · √2H_q (|e⟩⟨e|_x ⊗ reset ρ)
√2H_q†`. -/
theorem had_gate_density {y x : Fin n} (hyx : y ≠ x) (W : Fin 1 → Fin n) (hW : W 0 = x)
    (a b c e : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    frameIf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) c
      (frameIf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) b
        (frameIf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) e
          (frameIf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) a
            (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
              (projHalf (wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix *
                  wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) c *
                frameIf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b
                  (projHalf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) b *
                    (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix *
                        wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a *
                      prepW n W plusKet ρ *
                      projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix *
                        wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
                    projHalf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) b) *
                projHalf (wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix *
                  wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) c) *
              projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e)))) =
    (1 / 32 : ℂ) • (wireOp n y hMat *
      (wireOp n x (ecol e) * reset0 n x ρ * (wireOp n x (ecol e))ᴴ) * (wireOp n y hMat)ᴴ) := by
  have hZy := wireOp_pauliZ_herm (n := n) y
  have hZx := wireOp_pauliZ_herm (n := n) x
  have hP1 := pair_herm hyx _ _ pauliX_herm2 pauliZ_herm2
  have hP3 := pair_herm (Ne.symm hyx) _ _ pauliX_herm2 pauliX_herm2
  simp only [frameIf_cj, projHalf_cj hP1, projHalf_cj hZy, projHalf_cj hP3, projHalf_cj hZx, cj_cj]
  rw [← had_density hyx W hW a b c e ρ]
  unfold cj
  refine congrArg₂ _ (congrArg₂ _ ?_ rfl) (congrArg Matrix.conjTranspose ?_) <;>
    simp only [hadK, ite_mul_ite (wireOp_pauliZ_sq y), ite_mul_ite (wireOp_pauliX_sq y)]

/-- ppmc's `H` with the quarters on `X`, `Z`, `X`: the same operator. -/
theorem injections_hX (w : Fin n) :
    injQ (wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix) false *
        (injQ (wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix) false *
          injQ (wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix) false) =
      ((1 + Complex.I) / 2) • wireOp n w hMat := by
  rw [injQ_wireOp, injQ_wireOp, wireOp_mul_same, wireOp_mul_same, ← wireOp_smul]
  congr 1
  rw [pauliZ_eq, pauliX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

end FormalRV.Compile.Passes.Fusion
