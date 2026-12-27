import FormalRV.QParamPPM.Instrument
import FormalRV.Verifier.ProofGate

/-!
# The scratch pair's operators and the Kraus form of the branch semantics

The operators of one scratch pair (`Wires`: `Z_c`, `Z_h`, `X_h`, the projectors `P`, `Q`, `Pi0`,
`Pi1`, the corrections and the Kraus operators `splitK`, `eraseK`), their commutations, the reset
map, and the core identity `Wires.core` for one Kraus branch of the middle, with no use of states.
Then the Kraus form of `Instrument.evalBody` for a window (`kraus`, `evalBody_kraus`) and for a
window with loops (`WinL`, `evalBody_krausL`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped Matrix

namespace FormalRV.Compile.Passes.StreamZ

open FormalRV.PauliRotation

/-! ## §1. The operators of the scratch pair -/

section Algebra

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Kraus quadratic map `ρ ↦ K ρ K†`. -/
noncomputable def sand (K ρ : Matrix d d ℂ) : Matrix d d ℂ := K * ρ * Kᴴ

theorem sand_mul (K L ρ : Matrix d d ℂ) : sand (K * L) ρ = sand K (sand L ρ) := by
  simp [sand, Matrix.conjTranspose_mul, mul_assoc]

theorem sand_one (Y : Matrix d d ℂ) : sand 1 Y = Y := by simp [sand]

theorem sand_add (K X Y : Matrix d d ℂ) : sand K (X + Y) = sand K X + sand K Y := by
  simp [sand, mul_add, add_mul]

theorem sand_smul (K : Matrix d d ℂ) (c : ℂ) (X : Matrix d d ℂ) : sand K (c • X) = c • sand K X := by
  simp [sand]

theorem sand_zero (K : Matrix d d ℂ) : sand K 0 = 0 := by simp [sand]

theorem sand_sum {ι : Type*} (K : Matrix d d ℂ) (s : Finset ι) (f : ι → Matrix d d ℂ) :
    sand K (∑ i ∈ s, f i) = ∑ i ∈ s, sand K (f i) := by
  simp [sand, Finset.mul_sum, Finset.sum_mul]

theorem sand_conj (K G G' X : Matrix d d ℂ) (hG : K * G = G * K) (hG' : G' * Kᴴ = Kᴴ * G') :
    K * (G * X * G') * Kᴴ = G * (K * X * Kᴴ) * G' := by
  calc K * (G * X * G') * Kᴴ = (K * G) * X * (G' * Kᴴ) := by simp only [mul_assoc]
    _ = (G * K) * X * (Kᴴ * G') := by rw [hG, hG']
    _ = G * (K * X * Kᴴ) * G' := by simp only [mul_assoc]

theorem comm_conjTranspose {K M : Matrix d d ℂ} (hM : Mᴴ = M) (h : K * M = M * K) :
    M * Kᴴ = Kᴴ * M := by
  have := congrArg Matrix.conjTranspose h
  simpa [Matrix.conjTranspose_mul, hM] using! this

theorem projHalf_false' (M : Matrix d d ℂ) : projHalf M false = (2⁻¹ : ℂ) • (1 + M) := by
  simp [projHalf]

theorem projHalf_true' (M : Matrix d d ℂ) : projHalf M true = (2⁻¹ : ℂ) • (1 - M) := by
  simp [projHalf, sub_eq_add_neg]

/-- The three operators of one scratch pair: `Z = Z_c`, `A = Z_h`, `B = X_h`.  `c` is the cold wire,
`h` the scratch wire.  Hermitian involutions; `Z` commutes with `A` and `B`; `A` and `B`
anticommute. -/
structure Wires (d : Type*) [Fintype d] [DecidableEq d] where
  Z : Matrix d d ℂ
  A : Matrix d d ℂ
  B : Matrix d d ℂ
  herm_Z : Zᴴ = Z
  herm_A : Aᴴ = A
  herm_B : Bᴴ = B
  sq_Z : Z * Z = 1
  sq_A : A * A = 1
  sq_B : B * B = 1
  comm_ZA : Z * A = A * Z
  comm_ZB : Z * B = B * Z
  anti_AB : A * B = -(B * A)

namespace Wires

variable (W : Wires d)

/-- `Z_c Z_h = +1`. -/
noncomputable def P : Matrix d d ℂ := projHalf (W.Z * W.A) false
/-- `Z_c Z_h = -1`. -/
noncomputable def Q : Matrix d d ℂ := projHalf (W.Z * W.A) true
/-- `X_h = +1`. -/
noncomputable def Pi0 : Matrix d d ℂ := projHalf W.B false
/-- `X_h = -1`. -/
noncomputable def Pi1 : Matrix d d ℂ := projHalf W.B true

/-- Discard the scratch wire and leave it in `|+⟩`: `ρ ↦ Π₀ (ρ + Z_h ρ Z_h) Π₀`. -/
noncomputable def reset (X : Matrix d d ℂ) : Matrix d d ℂ := W.Pi0 * (X + W.A * X * W.A) * W.Pi0

/-- A correction applied when its record is set. -/
def corr (M : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ := if b then M else 1

/-- The Kraus operator of `splitZ` on the outcomes `b0` (of `X_h`) and `b1` (of `Z_c Z_h`). -/
noncomputable def splitK (b0 b1 : Bool) : Matrix d d ℂ :=
  corr W.B b1 * projHalf (W.Z * W.A) b1 * (corr W.A b0 * projHalf W.B b0)

/-- The Kraus operator of `eraseZ` on the outcome `b` of `X_h`: corrections `Z_c`, then `Z_h`. -/
noncomputable def eraseK (b : Bool) : Matrix d d ℂ := corr (W.A * W.Z) b * projHalf W.B b

theorem P_def : W.P = (2⁻¹ : ℂ) • (1 + W.Z * W.A) := projHalf_false' _
theorem Q_def : W.Q = (2⁻¹ : ℂ) • (1 - W.Z * W.A) := projHalf_true' _
theorem Pi0_def : W.Pi0 = (2⁻¹ : ℂ) • (1 + W.B) := projHalf_false' _
theorem Pi1_def : W.Pi1 = (2⁻¹ : ℂ) • (1 - W.B) := projHalf_true' _

theorem comm_AZ : W.A * W.Z = W.Z * W.A := W.comm_ZA.symm
theorem comm_BZ : W.B * W.Z = W.Z * W.B := W.comm_ZB.symm
theorem anti_BA : W.B * W.A = -(W.A * W.B) := by rw [W.anti_AB]; exact (neg_neg _).symm

theorem herm_ZA : (W.Z * W.A)ᴴ = W.Z * W.A := by
  rw [Matrix.conjTranspose_mul, W.herm_A, W.herm_Z, W.comm_AZ]

theorem herm_AZ : (W.A * W.Z)ᴴ = W.A * W.Z := by
  rw [Matrix.conjTranspose_mul, W.herm_A, W.herm_Z, W.comm_AZ]

theorem star_half : star (2⁻¹ : ℂ) = 2⁻¹ := by simp

theorem P_herm : W.Pᴴ = W.P := projHalf_hermitian _ W.herm_ZA false
theorem Q_herm : W.Qᴴ = W.Q := projHalf_hermitian _ W.herm_ZA true
theorem Pi0_herm : W.Pi0ᴴ = W.Pi0 := projHalf_hermitian _ W.herm_B false
theorem Pi1_herm : W.Pi1ᴴ = W.Pi1 := projHalf_hermitian _ W.herm_B true

/-! ### The projectors -/

theorem corr_true (M : Matrix d d ℂ) : corr M true = M := rfl
theorem corr_false (M : Matrix d d ℂ) : corr M false = 1 := rfl

theorem B_Pi0 : W.B * W.Pi0 = W.Pi0 := by
  rw [Pi0_def]; simp only [mul_smul_comm, mul_add, mul_one, W.sq_B]; module

theorem Pi0_B : W.Pi0 * W.B = W.Pi0 := by
  rw [Pi0_def]; simp only [smul_mul_assoc, add_mul, one_mul, W.sq_B]; module

theorem Pi0_idem : W.Pi0 * W.Pi0 = W.Pi0 := by
  rw [Pi0_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, W.sq_B]; module

theorem Pi1_Pi0 : W.Pi1 * W.Pi0 = 0 := by
  rw [Pi1_def, Pi0_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, W.sq_B]; module

theorem A_Pi1 : W.A * W.Pi1 = W.Pi0 * W.A := by
  rw [Pi1_def, Pi0_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, W.anti_AB]; module

theorem Pi1_A : W.Pi1 * W.A = W.A * W.Pi0 := by
  rw [Pi1_def, Pi0_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, W.anti_AB]; module

theorem Pi0_A : W.Pi0 * W.A = W.A * W.Pi1 := W.A_Pi1.symm

theorem ZA_sq : (W.Z * W.A) * (W.Z * W.A) = 1 := by
  calc (W.Z * W.A) * (W.Z * W.A) = W.Z * (W.A * W.Z) * W.A := by simp only [mul_assoc]
    _ = W.Z * (W.Z * W.A) * W.A := by rw [W.comm_AZ]
    _ = (W.Z * W.Z) * (W.A * W.A) := by simp only [mul_assoc]
    _ = 1 := by rw [W.sq_Z, W.sq_A, mul_one]

theorem B_ZA : W.B * (W.Z * W.A) = -((W.Z * W.A) * W.B) := by
  rw [← mul_assoc, W.comm_BZ, mul_assoc, W.anti_BA, mul_neg, ← mul_assoc]

theorem P_idem : W.P * W.P = W.P := by
  rw [P_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, W.ZA_sq]; module

theorem B_Q : W.B * W.Q = W.P * W.B := by
  rw [Q_def, P_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, W.B_ZA]; module

theorem Q_B : W.Q * W.B = W.B * W.P := by
  rw [Q_def, P_def]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, W.B_ZA]; module

/-! ### Commutations -/

theorem comm_Z_A : Commute W.Z W.A := W.comm_ZA
theorem comm_Z_B : Commute W.Z W.B := W.comm_ZB

theorem commute_P_of {K : Matrix d d ℂ} (hZ : Commute K W.Z) (hA : Commute K W.A) : Commute K W.P := by
  rw [P_def]; exact ((Commute.one_right K).add_right (hZ.mul_right hA)).smul_right _

theorem commute_Pi0_of {K : Matrix d d ℂ} (hB : Commute K W.B) : Commute K W.Pi0 := by
  rw [Pi0_def]; exact ((Commute.one_right K).add_right hB).smul_right _

theorem Z_Pi0 : W.Z * W.Pi0 = W.Pi0 * W.Z :=
  (W.commute_Pi0_of W.comm_Z_B).eq

theorem Pi0_A_Pi0 : W.Pi0 * W.A * W.Pi0 = 0 := by
  rw [W.Pi0_A, mul_assoc, W.Pi1_Pi0, mul_zero]

theorem Pi0_ZA_Pi0 : W.Pi0 * (W.Z * W.A) * W.Pi0 = 0 := by
  calc W.Pi0 * (W.Z * W.A) * W.Pi0 = (W.Pi0 * W.Z) * W.A * W.Pi0 := by simp only [mul_assoc]
    _ = W.Z * (W.Pi0 * W.A * W.Pi0) := by rw [← W.Z_Pi0]; simp only [mul_assoc]
    _ = 0 := by rw [W.Pi0_A_Pi0, mul_zero]

theorem Pi0_P_Pi0 : W.Pi0 * W.P * W.Pi0 = (2⁻¹ : ℂ) • W.Pi0 := by
  have h := W.Pi0_ZA_Pi0
  rw [P_def]
  calc W.Pi0 * ((2⁻¹ : ℂ) • (1 + W.Z * W.A)) * W.Pi0
      = (2⁻¹ : ℂ) • (W.Pi0 * W.Pi0 + W.Pi0 * (W.Z * W.A) * W.Pi0) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one]
    _ = (2⁻¹ : ℂ) • W.Pi0 := by rw [h, W.Pi0_idem, add_zero]

theorem Pi1_ZA_Pi0 : W.Pi1 * (W.Z * W.A) * W.Pi0 = W.Z * W.A * W.Pi0 := by
  have hZ1 : W.Z * W.Pi1 = W.Pi1 * W.Z := by
    rw [Pi1_def]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, W.comm_ZB]
  calc W.Pi1 * (W.Z * W.A) * W.Pi0 = (W.Pi1 * W.Z) * W.A * W.Pi0 := by simp only [mul_assoc]
    _ = W.Z * (W.Pi1 * W.A) * W.Pi0 := by rw [← hZ1]; simp only [mul_assoc]
    _ = W.Z * (W.A * W.Pi0) * W.Pi0 := by rw [W.Pi1_A]
    _ = W.Z * W.A * (W.Pi0 * W.Pi0) := by simp only [mul_assoc]
    _ = W.Z * W.A * W.Pi0 := by rw [W.Pi0_idem]

theorem Pi1_P_Pi0 : W.Pi1 * W.P * W.Pi0 = (2⁻¹ : ℂ) • (W.Z * W.A * W.Pi0) := by
  have h := W.Pi1_ZA_Pi0
  rw [P_def]
  calc W.Pi1 * ((2⁻¹ : ℂ) • (1 + W.Z * W.A)) * W.Pi0
      = (2⁻¹ : ℂ) • (W.Pi1 * W.Pi0 + W.Pi1 * (W.Z * W.A) * W.Pi0) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one]
    _ = (2⁻¹ : ℂ) • (W.Z * W.A * W.Pi0) := by rw [h, W.Pi1_Pi0, zero_add]

theorem Pi0_P_Pi1 : W.Pi0 * W.P * W.Pi1 = (2⁻¹ : ℂ) • (W.Pi0 * (W.Z * W.A)) := by
  have h := congrArg Matrix.conjTranspose W.Pi1_P_Pi0
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, W.Pi0_herm, W.Pi1_herm, W.P_herm,
    W.herm_ZA, star_half] at h
  simpa [mul_assoc] using! h

/-! ### The Kraus operators of the pair -/

theorem splitK_def (b0 b1 : Bool) :
    W.splitK b0 b1 = (corr W.B b1 * projHalf (W.Z * W.A) b1) * (corr W.A b0 * projHalf W.B b0) := rfl

theorem P_mul_kk1 (b : Bool) :
    W.P * (corr W.B b * projHalf (W.Z * W.A) b) = corr W.B b * projHalf (W.Z * W.A) b := by
  cases b
  · show W.P * (1 * W.P) = 1 * W.P
    rw [one_mul, W.P_idem]
  · show W.P * (W.B * W.Q) = W.B * W.Q
    rw [W.B_Q, ← mul_assoc, W.P_idem]

theorem P_mul_splitK (b0 b1 : Bool) : W.P * W.splitK b0 b1 = W.splitK b0 b1 := by
  rw [splitK_def, ← mul_assoc, W.P_mul_kk1]

/-- The first stage of `splitZ`: measure `X_h`, correct by `Z_h`. -/
theorem stage0 (ρ : Matrix d d ℂ) :
    ∑ b : Bool, sand (corr W.A b * projHalf W.B b) ρ = W.Pi0 * (ρ + W.A * ρ * W.A) * W.Pi0 := by
  rw [Fintype.sum_bool]
  have h1 : sand (corr W.A true * projHalf W.B true) ρ = W.Pi0 * (W.A * ρ * W.A) * W.Pi0 := by
    show sand (W.A * W.Pi1) ρ = _
    simp only [sand, Matrix.conjTranspose_mul, W.herm_A, W.Pi1_herm]
    rw [W.A_Pi1, W.Pi1_A]
    simp only [mul_assoc]
  have h0 : sand (corr W.A false * projHalf W.B false) ρ = W.Pi0 * ρ * W.Pi0 := by
    show sand (1 * W.Pi0) ρ = _
    simp [sand, W.Pi0_herm]
  rw [h1, h0, mul_add, add_mul, add_comm]

/-- The second stage: measure `Z_c Z_h`, correct by `X_h`; on a state with `X_h = +1`. -/
theorem stage1 (Y : Matrix d d ℂ) (hB : W.B * Y = Y) (hB' : Y * W.B = Y) :
    ∑ b : Bool, sand (corr W.B b * projHalf (W.Z * W.A) b) Y = (2 : ℂ) • (W.P * Y * W.P) := by
  rw [Fintype.sum_bool]
  have h1 : sand (corr W.B true * projHalf (W.Z * W.A) true) Y = W.P * Y * W.P := by
    show sand (W.B * W.Q) Y = _
    rw [W.B_Q]
    simp only [sand, Matrix.conjTranspose_mul, W.herm_B, W.P_herm]
    calc W.P * W.B * Y * (W.B * W.P) = W.P * (W.B * Y) * (W.B * W.P) := by simp only [mul_assoc]
      _ = W.P * Y * (W.B * W.P) := by rw [hB]
      _ = W.P * (Y * W.B) * W.P := by simp only [mul_assoc]
      _ = W.P * Y * W.P := by rw [hB']
  have h0 : sand (corr W.B false * projHalf (W.Z * W.A) false) Y = W.P * Y * W.P := by
    show sand (1 * W.P) Y = _
    simp [sand, W.P_herm]
  rw [h1, h0, two_smul]

theorem split_sum (ρ : Matrix d d ℂ) :
    ∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ
      = (2 : ℂ) • ((W.P * W.Pi0) * (ρ + W.A * ρ * W.A) * (W.Pi0 * W.P)) := by
  have h : ∀ b0 b1, sand (W.splitK b0 b1) ρ
      = sand (corr W.B b1 * projHalf (W.Z * W.A) b1) (sand (corr W.A b0 * projHalf W.B b0) ρ) := by
    intro b0 b1; rw [splitK_def, sand_mul]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← sand_sum]
  rw [W.stage0]
  rw [W.stage1 _ (by rw [← mul_assoc, ← mul_assoc, W.B_Pi0]) (by rw [mul_assoc _ W.Pi0 W.B, W.Pi0_B])]
  congr 1
  simp only [mul_assoc]

/-- `eraseZ` on a state supported on `Z_c Z_h = +1`, with `X_h = +1` in the middle. -/
theorem erase_sum (V : Matrix d d ℂ) (hV0 : W.Pi0 * V = V) (hV1 : V * W.Pi0 = V) :
    ∑ b : Bool, sand (W.eraseK b) ((2 : ℂ) • (W.P * V * W.P)) = V := by
  have hV : W.Pi0 * V * W.Pi0 = V := by rw [hV0, hV1]
  rw [Fintype.sum_bool]
  have h0 : sand (W.eraseK false) ((2 : ℂ) • (W.P * V * W.P)) = (2⁻¹ : ℂ) • V := by
    have e1 : W.Pi0 * (W.P * V * W.P) * W.Pi0 = (W.Pi0 * W.P * W.Pi0) * V * (W.Pi0 * W.P * W.Pi0) := by
      conv_lhs => rw [← hV]
      simp only [mul_assoc, W.Pi0_idem]
    show sand (1 * W.Pi0) _ = _
    rw [sand_smul]
    simp only [sand, one_mul, W.Pi0_herm]
    rw [e1, W.Pi0_P_Pi0]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hV]
    module
  have h1 : sand (W.eraseK true) ((2 : ℂ) • (W.P * V * W.P)) = (2⁻¹ : ℂ) • V := by
    have hAZ : (W.A * W.Z) * (W.Z * W.A) = 1 := by
      calc (W.A * W.Z) * (W.Z * W.A) = W.A * (W.Z * W.Z) * W.A := by simp only [mul_assoc]
        _ = 1 := by rw [W.sq_Z, mul_one, W.sq_A]
    have hZA : (W.Z * W.A) * (W.A * W.Z) = 1 := by
      calc (W.Z * W.A) * (W.A * W.Z) = W.Z * (W.A * W.A) * W.Z := by simp only [mul_assoc]
        _ = 1 := by rw [W.sq_A, mul_one, W.sq_Z]
    have e1 : W.Pi1 * (W.P * V * W.P) * W.Pi1 = (W.Pi1 * W.P * W.Pi0) * V * (W.Pi0 * W.P * W.Pi1) := by
      conv_lhs => rw [← hV]
      simp only [mul_assoc, W.Pi0_idem]
    have e2 : (W.Z * W.A * W.Pi0) * V * (W.Pi0 * (W.Z * W.A)) = (W.Z * W.A) * V * (W.Z * W.A) := by
      calc (W.Z * W.A * W.Pi0) * V * (W.Pi0 * (W.Z * W.A))
          = (W.Z * W.A) * (W.Pi0 * V * W.Pi0) * (W.Z * W.A) := by simp only [mul_assoc]
        _ = (W.Z * W.A) * V * (W.Z * W.A) := by rw [hV]
    have e3 : W.Pi1 * (W.P * V * W.P) * W.Pi1 = ((2⁻¹ : ℂ) * 2⁻¹) • ((W.Z * W.A) * V * (W.Z * W.A)) := by
      rw [e1, W.Pi1_P_Pi0, W.Pi0_P_Pi1]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [e2]
    have e4 : (W.A * W.Z) * ((W.Z * W.A) * V * (W.Z * W.A)) * (W.A * W.Z) = V := by
      calc (W.A * W.Z) * ((W.Z * W.A) * V * (W.Z * W.A)) * (W.A * W.Z)
          = ((W.A * W.Z) * (W.Z * W.A)) * V * ((W.Z * W.A) * (W.A * W.Z)) := by simp only [mul_assoc]
        _ = V := by rw [hAZ, hZA, one_mul, mul_one]
    show sand ((W.A * W.Z) * W.Pi1) _ = _
    rw [sand_smul]
    simp only [sand, Matrix.conjTranspose_mul, W.Pi1_herm, W.herm_AZ]
    calc (2 : ℂ) • ((W.A * W.Z) * W.Pi1 * (W.P * V * W.P) * (W.Pi1 * (W.A * W.Z)))
        = (2 : ℂ) • ((W.A * W.Z) * (W.Pi1 * (W.P * V * W.P) * W.Pi1) * (W.A * W.Z)) := by
          simp only [mul_assoc]
      _ = (2⁻¹ : ℂ) • V := by
          rw [e3]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
          rw [e4]
          module
  rw [h0, h1, ← add_smul]
  norm_num

/-! ### The reset map is additive -/

theorem reset_add (X Y : Matrix d d ℂ) : W.reset (X + Y) = W.reset X + W.reset Y := by
  simp only [reset, mul_add, add_mul]; abel

theorem reset_zero : W.reset 0 = 0 := by simp [reset]

theorem reset_listSum (l : List (Matrix d d ℂ)) : W.reset l.sum = (l.map W.reset).sum := by
  induction l with
  | nil => simp [reset_zero]
  | cons x xs ih => simp [reset_add, ih]

theorem reset_ite (p : Prop) [Decidable p] (X : Matrix d d ℂ) :
    W.reset (if p then X else 0) = if p then W.reset X else 0 := by
  split_ifs <;> simp [reset_zero]

/-! ### The core identity: one Kraus branch of the middle -/

/-- A Kraus operator `K` of the original run, commuting with the three operators, and the operator
`K'` of the rewritten run, equal to it on the `Z_c Z_h = +1` subspace (`K' P = K P`): the whole
composite `eraseZ ∘ K' ∘ splitZ`, with every record forgotten, is `K` followed by the reset. -/
theorem core (K K' ρ : Matrix d d ℂ) (hZ : K * W.Z = W.Z * K) (hA : K * W.A = W.A * K)
    (hB : K * W.B = W.B * K) (hP : K' * W.P = K * W.P) :
    ∑ b2 : Bool, sand (W.eraseK b2)
        (sand K' (∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ)) = W.reset (sand K ρ) := by
  have hKP : K * W.P = W.P * K := (W.commute_P_of hZ hA).eq
  have hKPi : K * W.Pi0 = W.Pi0 * K := (W.commute_Pi0_of hB).eq
  have hS : ∀ b0 b1, K' * W.splitK b0 b1 = K * W.splitK b0 b1 := by
    intro b0 b1
    calc K' * W.splitK b0 b1 = K' * (W.P * W.splitK b0 b1) := by rw [W.P_mul_splitK]
      _ = (K' * W.P) * W.splitK b0 b1 := by rw [mul_assoc]
      _ = (K * W.P) * W.splitK b0 b1 := by rw [hP]
      _ = K * (W.P * W.splitK b0 b1) := by rw [mul_assoc]
      _ = K * W.splitK b0 b1 := by rw [W.P_mul_splitK]
  have h1 : sand K' (∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ)
      = sand K (∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ) := by
    simp only [sand_sum, ← sand_mul, hS]
  have hG : K * (W.P * W.Pi0) = (W.P * W.Pi0) * K := by
    rw [← mul_assoc, hKP, mul_assoc, hKPi, mul_assoc]
  have hG' : (W.Pi0 * W.P) * Kᴴ = Kᴴ * (W.Pi0 * W.P) := by
    rw [mul_assoc, comm_conjTranspose W.P_herm hKP, ← mul_assoc,
      comm_conjTranspose W.Pi0_herm hKPi, mul_assoc]
  have hA' : W.A * Kᴴ = Kᴴ * W.A := comm_conjTranspose W.herm_A hA
  have hY : sand K (ρ + W.A * ρ * W.A) = sand K ρ + W.A * sand K ρ * W.A := by
    have hc : sand K (W.A * ρ * W.A) = W.A * sand K ρ * W.A := sand_conj K W.A W.A ρ hA hA'
    rw [sand_add, hc]
  rw [h1, W.split_sum, sand_smul]
  have h2 : sand K ((W.P * W.Pi0) * (ρ + W.A * ρ * W.A) * (W.Pi0 * W.P))
      = (W.P * W.Pi0) * (sand K (ρ + W.A * ρ * W.A)) * (W.Pi0 * W.P) :=
    sand_conj K _ _ _ hG hG'
  rw [h2, hY]
  set τ := sand K ρ with hτ
  have hV0 : W.Pi0 * (W.Pi0 * (τ + W.A * τ * W.A) * W.Pi0) = W.Pi0 * (τ + W.A * τ * W.A) * W.Pi0 := by
    rw [← mul_assoc, ← mul_assoc, W.Pi0_idem]
  have hV1 : (W.Pi0 * (τ + W.A * τ * W.A) * W.Pi0) * W.Pi0 = W.Pi0 * (τ + W.A * τ * W.A) * W.Pi0 := by
    rw [mul_assoc (W.Pi0 * (τ + W.A * τ * W.A)) W.Pi0 W.Pi0, W.Pi0_idem]
  have h3 := W.erase_sum _ hV0 hV1
  have h4 : (W.P * W.Pi0) * (τ + W.A * τ * W.A) * (W.Pi0 * W.P)
      = W.P * (W.Pi0 * (τ + W.A * τ * W.A) * W.Pi0) * W.P := by simp only [mul_assoc]
  rw [h4, h3]
  rfl

end Wires

end Algebra


/-! ## §2. Kraus form of the branch semantics

The records of a branch are one function `CReg → Nat → Bool` (`Instrument.State.records`).  Every
statement of a window is a list of Kraus branches: the records it leaves and its Kraus operator.
The semantics `Instrument.evalBody` of a loop-free window is the Kraus form of that list
(`evalBody_kraus`). -/

section Kraus

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The records of a branch. -/
abbrev Recs := CReg → Nat → Bool

/-- `State.write` on the records alone. -/
def writeRec (r : Recs) (reg : CReg) (i : Nat) (b : Bool) : Recs :=
  fun r' j => if r' = reg ∧ j = i then b else r r' j

/-- The Kraus branches of one statement: the records it leaves, and its Kraus operator. -/
abbrev KList (d : Type*) [Fintype d] [DecidableEq d] := List (Recs × Matrix d d ℂ)

/-- The Kraus branches of every atomic statement (a leaf or a call), from the current records. -/
abbrev AtomK (d : Type*) [Fintype d] [DecidableEq d] := Context → QParamPPMAST → Recs → KList d

/-- The branches of a state under a Kraus list. -/
noncomputable def applyK (L : KList d) (s : State (Density d)) : List (State (Density d)) :=
  L.map fun q => ⟨q.2 * s.quantum * q.2ᴴ, q.1⟩

/-- The leaf algebra of a Kraus map. -/
noncomputable def krausAlg (K : AtomK d) : LeafAlgebra (Density d) :=
  fun ctx p s => .ok (applyK (K ctx p s.records) s)

/-- The call algebra of a Kraus map. -/
noncomputable def krausCall (K : AtomK d) : CallAlgebra (Density d) :=
  fun ctx name args m s => .ok (applyK (K ctx (.call name args m) s.records) s)

/-- Run loop trips one after another, each a Kraus map of the records. -/
noncomputable def krausRun (f : Nat → Recs → KList d) : List Nat → Recs → KList d
  | [], r => [(r, 1)]
  | i :: is, r => (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2)

/-- The Kraus branches of a window, from the records `r`: sequencing composes the operators
(the later one on the left), a `when` or `when !` reads the record it names, a loop runs its
trips in the context of its binder. -/
noncomputable def kraus (K : AtomK d) : Context → QParamPPMAST → Recs → KList d
  | _, .nop, r => [(r, 1)]
  | ctx, .app a b, r =>
      (kraus K ctx a r).flatMap fun q => (kraus K ctx b q.1).map fun q' => (q'.1, q'.2 * q.2)
  | ctx, .cond c b, r => if r c.reg (ctx.index c.idx) then kraus K ctx b r else [(r, 1)]
  | ctx, .condNot c b, r => if r c.reg (ctx.index c.idx) then [(r, 1)] else kraus K ctx b r
  | ctx, .forRange v lo hi b, r =>
      krausRun (fun i => kraus K { ctx with env := (v, ctx.index lo + i) :: ctx.env } b)
        (List.range (ctx.index hi - ctx.index lo)) r
  | ctx, .forRangeH v lo hi b, r =>
      krausRun (fun i => kraus K { ctx with env := (v, ctx.index lo + i) :: ctx.env } b)
        (List.range (ctx.index hi - ctx.index lo)) r
  | ctx, .forRangeDown v hi b, r =>
      krausRun (fun i => kraus K { ctx with env := (v, i) :: ctx.env } b)
        (List.range (ctx.index hi)).reverse r
  | ctx, p, r => K ctx p r

/-- The statements a window may hold: structure is `nop`, `;`, `when` and `when !`; everything
else is an atom, and `Pr` holds of every atom.  A loop, a branch or an embedding is not a window. -/
def AllAtoms (Pr : QParamPPMAST → Prop) : QParamPPMAST → Prop
  | .nop => True
  | .app a b => AllAtoms Pr a ∧ AllAtoms Pr b
  | .cond _ b => AllAtoms Pr b
  | .condNot _ b => AllAtoms Pr b
  | .embed _ _ => False
  | .ite _ _ _ => False
  | .forRange _ _ _ _ => False
  | .forRangeH _ _ _ _ => False
  | .forRangeDown _ _ _ => False
  | p => Pr p

theorem AllAtoms.mono {Pr Pr' : QParamPPMAST → Prop} (h : ∀ p, Pr p → Pr' p) :
    ∀ p, AllAtoms Pr p → AllAtoms Pr' p
  | .nop, _ => trivial
  | .app a b, ⟨ha, hb⟩ => ⟨AllAtoms.mono h a ha, AllAtoms.mono h b hb⟩
  | .cond _ b, hb => AllAtoms.mono h b hb
  | .embed _ _, hp => hp.elim
  | .ite _ _ _, hp => hp.elim
  | .forRange _ _ _ _, hp => hp.elim
  | .forRangeH _ _ _ _, hp => hp.elim
  | .forRangeDown _ _ _, hp => hp.elim
  | .gate _g, hp => h _ hp
  | .rot _r, hp => h _ hp
  | .meas _q _c, hp => h _ hp
  | .measP _P _dst, hp => h _ hp
  | .frameP _P, hp => h _ hp
  | .call _nm _args _m, hp => h _ hp
  | .prepMagic _sp _dst, hp => h _ hp
  | .ppmRot _neg _ps _e _m _al _ah _cl _ch, hp => h _ hp
  | .frameC _r, hp => h _ hp
  | .parityC _v _n _src _q _dst, hp => h _ hp
  | .prepAutoCcz _dst, hp => h _ hp
  | .condNot _ b, hb => AllAtoms.mono h b hb

theorem applyK_comp (q : Recs × Matrix d d ℂ) (M : KList d) (s : State (Density d)) :
    applyK (M.map fun q' => (q'.1, q'.2 * q.2)) s = applyK M ⟨q.2 * s.quantum * q.2ᴴ, q.1⟩ := by
  simp [applyK, Matrix.conjTranspose_mul, mul_assoc]

theorem applyK_append (A B : KList d) (s : State (Density d)) :
    applyK (A ++ B) s = applyK A s ++ applyK B s := List.map_append

theorem collect_applyK (g : Recs → KList d) (L : KList d) (s : State (Density d)) :
    collect (fun t => (.ok (applyK (g t.records) t) : Result (Density d))) (applyK L s)
      = .ok (applyK (L.flatMap fun q => (g q.1).map fun q' => (q'.1, q'.2 * q.2)) s) := by
  induction L with
  | nil => simp [applyK, collect]
  | cons q L ih =>
      have h1 : applyK (q :: L) s = ⟨q.2 * s.quantum * q.2ᴴ, q.1⟩ :: applyK L s := rfl
      rw [h1]
      simp only [collect]
      rw [ih]
      simp only [List.flatMap_cons, applyK_append, applyK_comp]

theorem evalBody_kraus (K : AtomK d) (ctx : Context) (p : QParamPPMAST)
    (hp : AllAtoms (fun _ => True) p) (s : State (Density d)) :
    evalBody (krausAlg K) (krausCall K) ctx p s = .ok (applyK (kraus K ctx p s.records) s) := by
  induction p generalizing s with
  | nop =>
      cases s
      simp [evalBody, kraus, applyK, pureStep]
  | app a b iha ihb =>
      obtain ⟨ha, hb⟩ := hp
      have hf : evalBody (krausAlg K) (krausCall K) ctx b
          = fun t => (.ok (applyK (kraus K ctx b t.records) t) : Result (Density d)) :=
        funext fun t => ihb hb t
      simp only [evalBody, iha ha, follow]
      rw [hf, collect_applyK]
      rfl
  | cond c b ih =>
      simp only [evalBody, kraus]
      split
      · exact ih hp s
      · cases s
        simp [applyK, pureStep]
  | embed off b _ => exact hp.elim
  | ite pr a b _ _ => exact hp.elim
  | forRange v lo hi b _ => exact hp.elim
  | forRangeH v lo hi b _ => exact hp.elim
  | forRangeDown v hi b _ => exact hp.elim
  | call nm args m => rfl
  | gate g => rfl
  | rot r => rfl
  | meas q c => rfl
  | measP P dst => rfl
  | frameP P => rfl
  | prepMagic sp dst => rfl
  | ppmRot neg ps e m al ah cl ch => rfl
  | frameC r => rfl
  | parityC v n src q dst => rfl
  | prepAutoCcz dst => rfl
  | condNot c b ih =>
      simp only [evalBody, kraus]
      split
      · cases s
        simp [applyK, pureStep]
      · exact ih hp s

/-- Loop trips of Kraus form are one Kraus form. -/
theorem runIndices_kraus (g : Nat → Recs → KList d) (is : List Nat) (s : State (Density d)) :
    runIndices (fun i t => (.ok (applyK (g i t.records) t) : Result (Density d))) is s
      = .ok (applyK (krausRun g is s.records) s) := by
  induction is generalizing s with
  | nil =>
      cases s
      simp [runIndices, krausRun, applyK, pureStep]
  | cons i is ih =>
      simp only [runIndices, follow, krausRun]
      have hf : runIndices (fun i t => (.ok (applyK (g i t.records) t) : Result (Density d))) is
          = fun t => (.ok (applyK (krausRun g is t.records) t) : Result (Density d)) :=
        funext fun t => ih t
      rw [hf]
      show collect _ (applyK (g i s.records) s) = _
      rw [collect_applyK]

/-- A window with loops: structure, `when`, `when !`, loops over windows, and atoms. -/
def WinL : QParamPPMAST → Prop
  | .nop => True
  | .app a b => WinL a ∧ WinL b
  | .cond _ b => WinL b
  | .condNot _ b => WinL b
  | .forRange _ _ _ b => WinL b
  | .forRangeH _ _ _ b => WinL b
  | .forRangeDown _ _ b => WinL b
  | .embed _ _ => False
  | .ite _ _ _ => False
  | _ => True

theorem evalBody_krausL (K : AtomK d) (p : QParamPPMAST) (hp : WinL p) :
    ∀ (ctx : Context) (s : State (Density d)),
      evalBody (krausAlg K) (krausCall K) ctx p s = .ok (applyK (kraus K ctx p s.records) s) := by
  induction p with
  | nop =>
      intro ctx s
      cases s
      simp [evalBody, kraus, applyK, pureStep]
  | app a b iha ihb =>
      intro ctx s
      obtain ⟨ha, hb⟩ := hp
      have hf : evalBody (krausAlg K) (krausCall K) ctx b
          = fun t => (.ok (applyK (kraus K ctx b t.records) t) : Result (Density d)) :=
        funext fun t => ihb hb ctx t
      simp only [evalBody, iha ha ctx, follow]
      rw [hf, collect_applyK]
      rfl
  | cond c b ih =>
      intro ctx s
      simp only [evalBody, kraus]
      split
      · exact ih hp ctx s
      · cases s
        simp [applyK, pureStep]
  | embed off b _ => exact hp.elim
  | ite pr a b _ _ => exact hp.elim
  | forRange v lo hi b ih =>
      intro ctx s
      have hf : (fun i => evalBody (krausAlg K) (krausCall K)
            { ctx with env := (v, ctx.index lo + i) :: ctx.env } b)
          = fun i t => (.ok (applyK (kraus K { ctx with env := (v, ctx.index lo + i) :: ctx.env } b
              t.records) t) : Result (Density d)) :=
        funext fun i => funext fun t => ih hp _ t
      simp only [evalBody, kraus]
      rw [hf]
      exact runIndices_kraus _ _ s
  | forRangeH v lo hi b ih =>
      intro ctx s
      have hf : (fun i => evalBody (krausAlg K) (krausCall K)
            { ctx with env := (v, ctx.index lo + i) :: ctx.env } b)
          = fun i t => (.ok (applyK (kraus K { ctx with env := (v, ctx.index lo + i) :: ctx.env } b
              t.records) t) : Result (Density d)) :=
        funext fun i => funext fun t => ih hp _ t
      simp only [evalBody, kraus]
      rw [hf]
      exact runIndices_kraus _ _ s
  | forRangeDown v hi b ih =>
      intro ctx s
      have hf : (fun i => evalBody (krausAlg K) (krausCall K)
            { ctx with env := (v, i) :: ctx.env } b)
          = fun i t => (.ok (applyK (kraus K { ctx with env := (v, i) :: ctx.env } b
              t.records) t) : Result (Density d)) :=
        funext fun i => funext fun t => ih hp _ t
      simp only [evalBody, kraus]
      rw [hf]
      exact runIndices_kraus _ _ s
  | call nm args m => intro ctx s; rfl
  | gate g => intro ctx s; rfl
  | rot r => intro ctx s; rfl
  | meas q c => intro ctx s; rfl
  | measP P dst => intro ctx s; rfl
  | frameP P => intro ctx s; rfl
  | prepMagic sp dst => intro ctx s; rfl
  | ppmRot neg ps e m al ah cl ch => intro ctx s; rfl
  | frameC r => intro ctx s; rfl
  | parityC v n src q dst => intro ctx s; rfl
  | prepAutoCcz dst => intro ctx s; rfl
  | condNot c b ih =>
      intro ctx s
      simp only [evalBody, kraus]
      split
      · cases s
        simp [applyK, pureStep]
      · exact ih hp ctx s

end Kraus

end FormalRV.Compile.Passes.StreamZ

open FormalRV.Compile.Passes.StreamZ in
#verify_clean Wires.split_sum
open FormalRV.Compile.Passes.StreamZ in
#verify_clean Wires.erase_sum
open FormalRV.Compile.Passes.StreamZ in
#verify_clean Wires.core
open FormalRV.Compile.Passes.StreamZ in
#verify_clean evalBody_kraus
open FormalRV.Compile.Passes.StreamZ in
#verify_clean evalBody_krausL
