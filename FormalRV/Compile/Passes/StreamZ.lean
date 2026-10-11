import FormalRV.QParamPPM.Instrument
import FormalRV.Verifier.ProofGate

/-!
# The streaming pass `stream-z`: soundness

OCaml: `compiler/lib/stream_z.ml` (`prepare_qec --opt stream-z`), and `Ppm_transfer.split_z_at` and
`erase_z_branch_at`.  Design: `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §3 P4 and §5.

A cold logical `c` that is read only as a Z-type factor by a run `U` of leaves is read through a
scratch wire `h` instead:

    splitZ c h ;; U[Z_c ↦ Z_h] ;; eraseZ c h

* `splitZ`: measure `X_h`, correct by `Z_h`, measure `Z_c Z_h`, correct by `X_h`.  The state is then
  supported on `Z_c Z_h = +1`, where `Z_c` and `Z_h` are the same operator.
* every leaf of `U` commutes with `Z_c Z_h` (it reads `c` only through `Z_c`, and it does not touch
  `h`), so it acts the same through either wire;
* `eraseZ`: measure `X_h`, correct by `Z_c Z_h`.  `h` is left in `|+⟩`.

`stream_sound`: with the three fresh records forgotten, the composite is `U` followed by the reset
of `h` to `|+⟩`.  The statement is about the branch semantics `Instrument.evalBody` on density
matrices; the three records are `x`, `x+1`, `x+2` of the source register.

The semantics of the leaves enters as a Kraus map `K` (`Context → QParamPPMAST → Recs → …`): every
atomic statement is a list of Kraus operators, each with the records it leaves.  The Pauli-product
measurements and frames are given from the Pauli-product interpretation `axis`; every other leaf, and
every gadget call, is taken as given with its contract: the Kraus operators of the rewritten
statement agree with the original's on the `Z_c Z_h = +1` subspace (`KRel`).  For a call that
contract is the callee's spec being Z-only on the cold wires (`stream_sound_call`).

Contents.

* §1 the algebra of one pair (`Wires`, `core`): `splitZ`, the middle and `eraseZ` against `U` and the
  reset, with no use of states;
* §2 the Kraus form of `Instrument.evalBody` for windows, with loops (`evalBody_kraus`,
  `evalBody_krausL`);
* §3–§4 the contract `KRel`, forgetting the fresh records (`Oblivious`, `obs`), and
  `stream_sound_core` for one pair;
* §5 the Pauli-product leaves and the rewrite of the pass (`rewrite`, `LeafWin`):
  `stream_sound` (a window of leaves) and `stream_sound_call` (a call through its contract);
* §7–§9 `n` independent pairs (`coreN`, `Family`), and the loops the call-level pass emits:
  `stream_sound_loop` and `stream_sound_call_loop`;
* §6 the hypotheses are satisfiable (`exampleWires`).

What is not proved: that a callee body satisfying the Z-only criterion of the OCaml analysis
(`base_only`, one cold pattern, a strictly increasing wire map) satisfies the call contract `hspec`
(the contract is a hypothesis of `stream_sound_call` and `stream_sound_call_loop`); that the Pauli
interpretation `axisMat` satisfies `PauliModel`; `sel` factors and the other leaves (`ppmRot`,
`prepMagic`) are only through their contract `OtherOK`.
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
  simpa [Matrix.conjTranspose_mul, hM] using this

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

theorem projHalf_herm (M : Matrix d d ℂ) (h : Mᴴ = M) (b : Bool) : (projHalf M b)ᴴ = projHalf M b := by
  cases b
  · rw [projHalf_false']; simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, h]
  · rw [projHalf_true']; simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, h]

theorem P_herm : W.Pᴴ = W.P := projHalf_herm _ W.herm_ZA false
theorem Q_herm : W.Qᴴ = W.Q := projHalf_herm _ W.herm_ZA true
theorem Pi0_herm : W.Pi0ᴴ = W.Pi0 := projHalf_herm _ W.herm_B false
theorem Pi1_herm : W.Pi1ᴴ = W.Pi1 := projHalf_herm _ W.herm_B true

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
  simpa [mul_assoc] using h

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
    rw [sand_add]
    congr 1
    show K * (W.A * ρ * W.A) * Kᴴ = W.A * (K * ρ * Kᴴ) * W.A
    exact sand_conj K W.A W.A ρ hA hA'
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
  | .gate g, hp => h _ hp
  | .rot r, hp => h _ hp
  | .meas q c, hp => h _ hp
  | .measP P dst, hp => h _ hp
  | .frameP P, hp => h _ hp
  | .call nm args m, hp => h _ hp
  | .prepMagic sp dst, hp => h _ hp
  | .ppmRot neg ps e m al ah cl ch, hp => h _ hp
  | .frameC r, hp => h _ hp
  | .parityC v n src q dst, hp => h _ hp
  | .prepAutoCcz dst, hp => h _ hp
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


/-! ## §3. Rewriting a window, and forgetting records -/

section Main

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Statements that are neither structure nor a loop: leaves and calls. -/
def IsAtom : QParamPPMAST → Prop
  | .nop | .app _ _ | .cond _ _ | .condNot _ _ | .embed _ _ | .ite _ _ _ | .forRange _ _ _ _
  | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => False
  | _ => True

theorem kraus_atom (K : AtomK d) (ctx : Context) (p : QParamPPMAST) (hp : IsAtom p) (r : Recs) :
    kraus K ctx p r = K ctx p r := by
  cases p <;> first | exact hp.elim | rfl

theorem allAtoms_of_atom (p : QParamPPMAST) (hp : IsAtom p) : AllAtoms (fun _ => True) p := by
  cases p <;> first | exact hp.elim | trivial

/-- The relation of a Kraus branch of a window to the branch of its rewrite: the same records; the
original operator commutes with the three operators of the scratch pair; and the rewrite agrees with
it on `Z_c Z_h = +1`. -/
structure KRel (W : Wires d) (x y : Recs × Matrix d d ℂ) : Prop where
  recs : x.1 = y.1
  commZ : x.2 * W.Z = W.Z * x.2
  commA : x.2 * W.A = W.A * x.2
  commB : x.2 * W.B = W.B * x.2
  agree : y.2 * W.P = x.2 * W.P

/-- The window `U'`, run in the context `ctx'`, rewrites the window `U`, run in `ctx`: the same
structure, the same record read by every `when`, and atoms related by the contract `KRel`. -/
inductive Rewrites (W : Wires d) (K : AtomK d) (ctx ctx' : Context) :
    QParamPPMAST → QParamPPMAST → Prop
  | nop : Rewrites W K ctx ctx' .nop .nop
  | app {a a' b b' : QParamPPMAST} : Rewrites W K ctx ctx' a a' → Rewrites W K ctx ctx' b b' →
      Rewrites W K ctx ctx' (.app a b) (.app a' b')
  | cond {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      Rewrites W K ctx ctx' b b' → Rewrites W K ctx ctx' (.cond c b) (.cond c b')
  | condNot {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      Rewrites W K ctx ctx' b b' → Rewrites W K ctx ctx' (.condNot c b) (.condNot c b')
  | atom {p p' : QParamPPMAST} : IsAtom p → IsAtom p' →
      (∀ r, List.Forall₂ (KRel W) (K ctx p r) (K ctx' p' r)) → Rewrites W K ctx ctx' p p'

theorem Rewrites.window {W : Wires d} {K : AtomK d} {ctx ctx' : Context} {U U' : QParamPPMAST}
    (h : Rewrites W K ctx ctx' U U') : AllAtoms (fun _ => True) U ∧ AllAtoms (fun _ => True) U' := by
  induction h with
  | nop => exact ⟨trivial, trivial⟩
  | app _ _ iha ihb => exact ⟨⟨iha.1, ihb.1⟩, ⟨iha.2, ihb.2⟩⟩
  | cond _ _ ih => exact ih
  | condNot _ _ ih => exact ih
  | atom hp hp' _ => exact ⟨allAtoms_of_atom _ hp, allAtoms_of_atom _ hp'⟩

theorem forall₂_flatMap {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') {f : α → List γ} {g : β → List δ}
    (hf : ∀ x y, R x y → List.Forall₂ S (f x) (g y)) :
    List.Forall₂ S (l.flatMap f) (l'.flatMap g) := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
      simp only [List.flatMap_cons]
      exact List.rel_append (hf _ _ hxy) ih

theorem forall₂_map {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') {f : α → γ} {g : β → δ}
    (hf : ∀ x y, R x y → S (f x) (g y)) :
    List.Forall₂ S (l.map f) (l'.map g) := by
  induction h with
  | nil => simp
  | cons hxy _ ih => exact List.Forall₂.cons (hf _ _ hxy) ih

theorem forall₂_sum_map {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {f : α → Matrix d d ℂ} {g : β → Matrix d d ℂ}
    (hfg : ∀ x y, R x y → g y = f x) : (l'.map g).sum = (l.map f).sum := by
  induction h with
  | nil => simp
  | cons hxy _ ih => simp [hfg _ _ hxy, ih]

theorem kraus_rel (W : Wires d) (K : AtomK d) (ctx ctx' : Context) {U U' : QParamPPMAST}
    (h : Rewrites W K ctx ctx' U U') (r : Recs) :
    List.Forall₂ (KRel W) (kraus K ctx U r) (kraus K ctx' U' r) := by
  induction h generalizing r with
  | nop =>
      refine List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
  | @app a a' b b' ha hb iha ihb =>
      simp only [kraus]
      refine forall₂_flatMap (iha r) ?_
      intro q q' hq
      rw [← hq.recs]
      refine forall₂_map (ihb q.1) ?_
      intro x y hxy
      have hqP : q.2 * W.P = W.P * q.2 := (W.commute_P_of hq.commZ hq.commA).eq
      refine ⟨hxy.recs, ?_, ?_, ?_, ?_⟩
      · show x.2 * q.2 * W.Z = W.Z * (x.2 * q.2)
        rw [mul_assoc, hq.commZ, ← mul_assoc, hxy.commZ, mul_assoc]
      · show x.2 * q.2 * W.A = W.A * (x.2 * q.2)
        rw [mul_assoc, hq.commA, ← mul_assoc, hxy.commA, mul_assoc]
      · show x.2 * q.2 * W.B = W.B * (x.2 * q.2)
        rw [mul_assoc, hq.commB, ← mul_assoc, hxy.commB, mul_assoc]
      · show y.2 * q'.2 * W.P = x.2 * q.2 * W.P
        calc y.2 * q'.2 * W.P = y.2 * (q'.2 * W.P) := by rw [mul_assoc]
          _ = y.2 * (q.2 * W.P) := by rw [hq.agree]
          _ = y.2 * (W.P * q.2) := by rw [hqP]
          _ = (y.2 * W.P) * q.2 := by rw [mul_assoc]
          _ = (x.2 * W.P) * q.2 := by rw [hxy.agree]
          _ = x.2 * (W.P * q.2) := by rw [mul_assoc]
          _ = x.2 * (q.2 * W.P) := by rw [hqP]
          _ = x.2 * q.2 * W.P := by rw [mul_assoc]
  | @cond c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact ih r
      · exact List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
  | @condNot c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact List.Forall₂.cons ⟨rfl, by simp, by simp, by simp, rfl⟩ List.Forall₂.nil
      · exact ih r
  | atom hp hp' hat =>
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx' _ hp']
      exact hat r

/-! ### Forgetting the fresh records -/

/-- Two record states agree outside `slot`. -/
def Same (slot : CReg → Nat → Prop) (r r' : Recs) : Prop :=
  ∀ reg i, ¬ slot reg i → r reg i = r' reg i

/-- The records `r1`, with the slots overwritten by `r0`. -/
noncomputable def ovr (slot : CReg → Nat → Prop) (r0 r1 : Recs) : Recs :=
  fun reg i => if slot reg i then r0 reg i else r1 reg i

/-- A Kraus map that neither reads nor writes the slots: from records that differ only on the slots
it gives the same branches, with the slots carrying the new records. -/
def Oblivious (slot : CReg → Nat → Prop) (L : Recs → KList d) : Prop :=
  ∀ r r', Same slot r r' → L r' = (L r).map fun q => (ovr slot r' q.1, q.2)

theorem ovr_of_same {slot : CReg → Nat → Prop} {r r' : Recs} (h : Same slot r r') :
    ovr slot r' r = r' := by
  funext reg i
  by_cases hs : slot reg i
  · simp [ovr, hs]
  · simp [ovr, hs, h reg i hs]

theorem ovr_ovr (slot : CReg → Nat → Prop) (r' q q' : Recs) :
    ovr slot (ovr slot r' q) q' = ovr slot r' q' := by
  funext reg i
  by_cases hs : slot reg i <;> simp [ovr, hs]

theorem same_ovr_self (slot : CReg → Nat → Prop) (r' q : Recs) : Same slot q (ovr slot r' q) := by
  intro reg i hs; simp [ovr, hs]

theorem same_ovr_iff {slot FS : CReg → Nat → Prop} (hs : ∀ reg i, slot reg i → FS reg i)
    (r0 r1 rec : Recs) : Same FS (ovr slot r0 r1) rec ↔ Same FS r1 rec := by
  constructor
  · intro h reg i hf
    have := h reg i hf
    have hn : ¬ slot reg i := fun h' => hf (hs _ _ h')
    simpa [ovr, hn] using this
  · intro h reg i hf
    have hn : ¬ slot reg i := fun h' => hf (hs _ _ h')
    simpa [ovr, hn] using h reg i hf

/-- The atoms of a window that is oblivious to the slots: every atom is, and no `when` or `when !`
reads one. -/
inductive Obl (slot : CReg → Nat → Prop) (K : AtomK d) (ctx : Context) : QParamPPMAST → Prop
  | nop : Obl slot K ctx .nop
  | app {a b : QParamPPMAST} : Obl slot K ctx a → Obl slot K ctx b → Obl slot K ctx (.app a b)
  | cond {c : CSite} {b : QParamPPMAST} : ¬ slot c.reg (ctx.index c.idx) → Obl slot K ctx b →
      Obl slot K ctx (.cond c b)
  | condNot {c : CSite} {b : QParamPPMAST} : ¬ slot c.reg (ctx.index c.idx) → Obl slot K ctx b →
      Obl slot K ctx (.condNot c b)
  | atom {p : QParamPPMAST} : IsAtom p → Oblivious slot (K ctx p) → Obl slot K ctx p

theorem kraus_oblivious {slot : CReg → Nat → Prop} {K : AtomK d} {ctx : Context}
    {U : QParamPPMAST} (h : Obl slot K ctx U) : Oblivious slot (kraus K ctx U) := by
  induction h with
  | nop =>
      intro r r' hr
      simp [kraus, ovr_of_same hr]
  | @app a b ha hb iha ihb =>
      intro r r' hr
      simp only [kraus]
      rw [iha r r' hr, List.flatMap_map, List.map_flatMap]
      congr 1
      funext q
      rw [ihb q.1 (ovr slot r' q.1) (same_ovr_self slot r' q.1)]
      simp [List.map_map, Function.comp_def, ovr_ovr]
  | @cond c b hs hb ih =>
      intro r r' hr
      have hrr : r' c.reg (ctx.index c.idx) = r c.reg (ctx.index c.idx) := (hr _ _ hs).symm
      simp only [kraus, hrr]
      split
      · exact ih r r' hr
      · simp [ovr_of_same hr]
  | @condNot c b hs hb ih =>
      intro r r' hr
      have hrr : r' c.reg (ctx.index c.idx) = r c.reg (ctx.index c.idx) := (hr _ _ hs).symm
      simp only [kraus, hrr]
      split
      · simp [ovr_of_same hr]
      · exact ih r r' hr
  | atom hp hob =>
      intro r r' hr
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx _ hp]
      exact hob r r' hr

end Main


/-! ## §4. The pair `splitZ` / `eraseZ`, and the theorem -/

section Assembly

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The branches of a state, with the records outside `FS` equal to `rec` kept and the others
traced out (summed over). -/
noncomputable def obs (FS : CReg → Nat → Prop) (res : Result (Density d)) (rec : Recs) : Density d :=
  match res with
  | .error _ => 0
  | .ok ss => (ss.map fun t => if Same FS t.records rec then t.quantum else 0).sum

/-- `obs` of a Kraus list, on the density matrix `ρ`. -/
noncomputable def osum (FS : CReg → Nat → Prop) (L : KList d) (ρ : Matrix d d ℂ) (rec : Recs) :
    Matrix d d ℂ :=
  (L.map fun q => if Same FS q.1 rec then sand q.2 ρ else 0).sum

theorem obs_applyK (FS : CReg → Nat → Prop) (L : KList d) (s : State (Density d)) (rec : Recs) :
    obs FS (.ok (applyK L s)) rec = osum FS L s.quantum rec := by
  simp [obs, osum, applyK, sand, List.map_map, Function.comp_def]

theorem osum_append (FS : CReg → Nat → Prop) (A B : KList d) (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (A ++ B) ρ rec = osum FS A ρ rec + osum FS B ρ rec := by
  simp [osum]

theorem osum_flatMap (FS : CReg → Nat → Prop) {α : Type*} (l : List α) (f : α → KList d)
    (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (l.flatMap f) ρ rec = (l.map fun x => osum FS (f x) ρ rec).sum := by
  induction l with
  | nil => simp [osum]
  | cons x xs ih => simp [List.flatMap_cons, osum_append, ih]

theorem osum_comp (FS : CReg → Nat → Prop) (q : Recs × Matrix d d ℂ) (M : KList d)
    (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (M.map fun q' => (q'.1, q'.2 * q.2)) ρ rec = osum FS M (sand q.2 ρ) rec := by
  simp [osum, List.map_map, Function.comp_def, sand_mul]

theorem osum_app (FS : CReg → Nat → Prop) (K : AtomK d) (ctx : Context) (a b : QParamPPMAST)
    (r : Recs) (ρ : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app a b) r) ρ rec
      = ((kraus K ctx a r).map fun q => osum FS (kraus K ctx b q.1) (sand q.2 ρ) rec).sum := by
  simp only [kraus]
  rw [osum_flatMap]
  simp only [osum_comp]

/-- `split_z c → h` (`Ppm_transfer.split_z_at`): measure `X_h`, correct by `Z_h`, measure
`Z_c Z_h`, correct by `X_h`; the records are `x0` and `x1`. -/
def splitAst (c h x0 x1 : GExpr) : QParamPPMAST :=
  .app (.measP [⟨h, .x, .q⟩] ⟨x0, .c⟩)
    (.app (.cond ⟨x0, .c⟩ (.frameP [⟨h, .z, .q⟩]))
      (.app (.measP [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] ⟨x1, .c⟩)
        (.cond ⟨x1, .c⟩ (.frameP [⟨h, .x, .q⟩]))))

/-- `erase_z_branch c ← h` (`Ppm_transfer.erase_z_branch_at`): measure `X_h`, correct `Z_c`, `Z_h`;
the record is `x2`. -/
def eraseAst (c h x2 : GExpr) : QParamPPMAST :=
  .app (.measP [⟨h, .x, .q⟩] ⟨x2, .c⟩)
    (.app (.cond ⟨x2, .c⟩ (.frameP [⟨c, .z, .q⟩])) (.cond ⟨x2, .c⟩ (.frameP [⟨h, .z, .q⟩])))

/-- The two Kraus branches of a measurement of `M`, recorded at `reg[i]`. -/
noncomputable def measK (M : Matrix d d ℂ) (reg : CReg) (i : Nat) (r : Recs) : KList d :=
  [(writeRec r reg i false, projHalf M false), (writeRec r reg i true, projHalf M true)]

/-- What the Kraus map `K` does to the seven atoms of the pair: measurements of the Pauli products
`X_h`, `Z_c Z_h`, and frames `Z_h`, `X_h`, `Z_c`. -/
structure PairAtoms (W : Wires d) (K : AtomK d) (ctx : Context) (c h x0 x1 x2 : GExpr) : Prop where
  mx0 : ∀ r, K ctx (.measP [⟨h, .x, .q⟩] ⟨x0, .c⟩) r = measK W.B .c (ctx.index x0) r
  zh : ∀ r, K ctx (.frameP [⟨h, .z, .q⟩]) r = [(r, W.A)]
  mzz : ∀ r, K ctx (.measP [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] ⟨x1, .c⟩) r
      = measK (W.Z * W.A) .c (ctx.index x1) r
  xh : ∀ r, K ctx (.frameP [⟨h, .x, .q⟩]) r = [(r, W.B)]
  mx2 : ∀ r, K ctx (.measP [⟨h, .x, .q⟩] ⟨x2, .c⟩) r = measK W.B .c (ctx.index x2) r
  zc : ∀ r, K ctx (.frameP [⟨c, .z, .q⟩]) r = [(r, W.Z)]

/-- The three fresh records: `c[x0]`, `c[x1]`, `c[x2]`. -/
def slotOf (ctx : Context) (x0 x1 x2 : GExpr) : CReg → Nat → Prop :=
  fun reg i => reg = .c ∧ (i = ctx.index x0 ∨ i = ctx.index x1 ∨ i = ctx.index x2)

@[simp] theorem writeRec_same (r : Recs) (reg : CReg) (i : Nat) (b : Bool) :
    writeRec r reg i b reg i = b := by simp [writeRec]

theorem same_refl (slot : CReg → Nat → Prop) (r : Recs) : Same slot r r := fun _ _ _ => rfl

theorem same_trans {slot : CReg → Nat → Prop} {r r' r'' : Recs} (h : Same slot r r')
    (h' : Same slot r' r'') : Same slot r r'' := fun reg i hs => (h reg i hs).trans (h' reg i hs)

theorem same_write (slot : CReg → Nat → Prop) (r : Recs) (reg : CReg) (i : Nat) (b : Bool)
    (hs : slot reg i) : Same slot r (writeRec r reg i b) := by
  intro reg' i' hn
  have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hs)
  simp [writeRec, this]

theorem same_write_iff {FS : CReg → Nat → Prop} {reg : CReg} {i : Nat} (hFS : FS reg i)
    (r : Recs) (b : Bool) (rec : Recs) : Same FS (writeRec r reg i b) rec ↔ Same FS r rec := by
  constructor
  · intro h reg' i' hn
    have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hFS)
    simpa [writeRec, this] using h reg' i' hn
  · intro h reg' i' hn
    have : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hFS)
    simpa [writeRec, this] using h reg' i' hn

@[simp] theorem kraus_measP (K : AtomK d) (ctx : Context) (ps : List PFactorS) (dst : CSite) (r : Recs) :
    kraus K ctx (.measP ps dst) r = K ctx (.measP ps dst) r := rfl

@[simp] theorem kraus_frameP (K : AtomK d) (ctx : Context) (ps : List PFactorS) (r : Recs) :
    kraus K ctx (.frameP ps) r = K ctx (.frameP ps) r := rfl

theorem kraus_erase {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (r : Recs) :
    kraus K ctx (eraseAst c h x2) r
      = [(writeRec r .c (ctx.index x2) false, W.eraseK false),
         (writeRec r .c (ctx.index x2) true, W.eraseK true)] := by
  simp [eraseAst, kraus, hP.mx2, hP.zc, hP.zh, measK, Wires.eraseK, Wires.corr]

theorem kraus_split {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (r : Recs) :
    kraus K ctx (splitAst c h x0 x1) r
      = [(writeRec (writeRec r .c (ctx.index x0) false) .c (ctx.index x1) false, W.splitK false false),
         (writeRec (writeRec r .c (ctx.index x0) false) .c (ctx.index x1) true, W.splitK false true),
         (writeRec (writeRec r .c (ctx.index x0) true) .c (ctx.index x1) false, W.splitK true false),
         (writeRec (writeRec r .c (ctx.index x0) true) .c (ctx.index x1) true, W.splitK true true)] := by
  simp [splitAst, kraus, hP.mx0, hP.zh, hP.mzz, hP.xh, measK, Wires.splitK, Wires.corr, mul_assoc]

end Assembly


section Core

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem osum_erase {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) {FS : CReg → Nat → Prop} (hFS : FS .c (ctx.index x2))
    (r2 : Recs) (ρ2 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (eraseAst c h x2) r2) ρ2 rec
      = if Same FS r2 rec then ∑ b : Bool, sand (W.eraseK b) ρ2 else 0 := by
  rw [kraus_erase hP]
  simp only [osum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, same_write_iff hFS,
    add_zero]
  rw [Fintype.sum_bool]
  split_ifs <;> simp [add_comm]

/-- The middle of the composite, from any records that agree with `r` outside the slots: the
Kraus branches of the rewritten window, each followed by `eraseZ`, with the records outside `FS`
compared with `rec`.  It does not depend on the records the split left in the slots. -/
theorem mid_osum {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) {FS : CReg → Nat → Prop}
    (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    {U' : QParamPPMAST} (hobl : Obl (slotOf ctx x0 x1 x2) K ctx U')
    (r R : Recs) (hR : Same (slotOf ctx x0 x1 x2) r R) (ρ1 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app U' (eraseAst c h x2)) R) ρ1 rec
      = ((kraus K ctx U' r).map fun q =>
          if Same FS q.1 rec then ∑ b : Bool, sand (W.eraseK b) (sand q.2 ρ1) else 0).sum := by
  have h2 : FS .c (ctx.index x2) := hFS _ _ ⟨rfl, Or.inr (Or.inr rfl)⟩
  rw [osum_app, kraus_oblivious hobl r R hR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp, osum_erase hP h2, same_ovr_iff hFS]

/-- **`stream_sound`, abstractly.**  The window `U'` rewrites `U` (its atoms are related by the
contract `KRel`: the original's Kraus operators commute with the scratch pair `Z_c`, `Z_h`, `X_h`,
and the rewrite's agree with them on `Z_c Z_h = +1`), and `U'` neither reads nor writes the three
fresh records `c[x0]`, `c[x1]`, `c[x2]`.  Then `splitZ ;; U' ;; eraseZ`, with the records in `FS`
(containing the three) traced out, is `U` followed by the reset of `h` to `|+⟩`: for every state
and every record valuation.  The branch semantics is `Instrument.evalBody`. -/
theorem stream_sound_core {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2)
    {U U' : QParamPPMAST} (hrew : Rewrites W K ctx ctx U U')
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (hobl : Obl (slotOf ctx x0 x1 x2) K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (splitAst c h x0 x1) (.app U' (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) := by
  obtain ⟨hU, hU'⟩ := hrew.window
  have hsplit : AllAtoms (fun _ => True) (splitAst c h x0 x1) := by simp [splitAst, AllAtoms]
  have herase : AllAtoms (fun _ => True) (eraseAst c h x2) := by simp [eraseAst, AllAtoms]
  have hcomp : AllAtoms (fun _ => True)
      (.app (splitAst c h x0 x1) (.app U' (eraseAst c h x2))) := ⟨hsplit, hU', herase⟩
  rw [evalBody_kraus K ctx _ hcomp s, evalBody_kraus K ctx U hU s, obs_applyK, obs_applyK]
  generalize s.records = r
  generalize s.quantum = ρ
  have hsl : ∀ b0 b1, Same (slotOf ctx x0 x1 x2) r
      (writeRec (writeRec r .c (ctx.index x0) b0) .c (ctx.index x1) b1) := by
    intro b0 b1
    exact same_trans (same_write _ r .c _ b0 ⟨rfl, Or.inl rfl⟩)
      (same_write _ _ .c _ b1 ⟨rfl, Or.inr (Or.inl rfl)⟩)
  set T : Matrix d d ℂ → Matrix d d ℂ := fun ρ1 =>
    ((kraus K ctx U' r).map fun q =>
      if Same FS q.1 rec then ∑ b : Bool, sand (W.eraseK b) (sand q.2 ρ1) else 0).sum with hT
  have hTadd : ∀ X Y, T (X + Y) = T X + T Y := by
    intro X Y
    simp only [hT, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro q _
    split_ifs
    · simp [sand_add, Finset.sum_add_distrib]
    · simp
  have hmid : ∀ b0 b1 ρ1, osum FS (kraus K ctx (.app U' (eraseAst c h x2))
      (writeRec (writeRec r .c (ctx.index x0) b0) .c (ctx.index x1) b1)) ρ1 rec = T ρ1 :=
    fun b0 b1 ρ1 => mid_osum hP hFS hobl r _ (hsl b0 b1) ρ1 rec
  rw [osum_app, kraus_split hP]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmid]
  rw [← hTadd, ← hTadd, ← hTadd]
  have hsum : sand (W.splitK false false) ρ + (sand (W.splitK false true) ρ
      + (sand (W.splitK true false) ρ + sand (W.splitK true true) ρ))
      = ∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) ρ := by
    simp [Fintype.sum_bool]
    abel
  rw [hsum]
  have hrel := kraus_rel W K ctx ctx hrew r
  rw [osum, W.reset_listSum, List.map_map]
  simp only [Function.comp_def, W.reset_ite]
  refine forall₂_sum_map hrel ?_
  intro p q hpq
  rw [← hpq.recs]
  split_ifs
  · exact W.core p.2 q.2 ρ hpq.commZ hpq.commA hpq.commB hpq.agree
  · rfl

end Core


/-! ## §5. The Pauli-product leaves, and the rewrite of a window -/

section Pauli

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The pass's replacement of one factor: `Z_c` becomes `Z_h` (the other factors are kept). -/
noncomputable def rwFactor (c h : GExpr) (f : PFactorS) : PFactorS :=
  if f.reg = .q ∧ f.qubit = c then { f with qubit := h } else f

/-- The rewrite of a window by the pass: every factor on the data wire `c` is moved to `h`.  (A
`meas q` is the Z-measurement of `q`.) -/
noncomputable def rewrite (c h : GExpr) : QParamPPMAST → QParamPPMAST
  | .nop => .nop
  | .app a b => .app (rewrite c h a) (rewrite c h b)
  | .cond s b => .cond s (rewrite c h b)
  | .condNot s b => .condNot s (rewrite c h b)
  | .measP ps dst => .measP (ps.map (rwFactor c h)) dst
  | .frameP ps => .frameP (ps.map (rwFactor c h))
  | .meas q dst => .meas (if q = c then h else q) dst
  | .ppmRot neg ps e m al ah cl cH => .ppmRot neg (ps.map (rwFactor c h)) e m al ah cl cH
  | p => p

/-- Every factor on the data wire `c` is `Z`. -/
def ZOnly (c : GExpr) (ps : List PFactorS) : Prop :=
  ∀ f ∈ ps, f.reg = .q → f.qubit = c → f.kind = .z

/-- No factor is on the data wire `h`. -/
def Avoids (h : GExpr) (ps : List PFactorS) : Prop :=
  ∀ f ∈ ps, f.reg = .q → f.qubit ≠ h

theorem isAtom_rewrite (c h : GExpr) (p : QParamPPMAST) (hp : IsAtom p) : IsAtom (rewrite c h p) := by
  cases p <;> first | exact hp.elim | simp [rewrite, IsAtom]

/-- The Kraus map of the Pauli-product leaves: a measurement of `axis ps` records its outcome, a
frame applies `axis ps`; every other atom is `other`.  A `meas q` measures `Z_q`. -/
noncomputable def pauliK (axis : Context → List PFactorS → Matrix d d ℂ) (other : AtomK d) : AtomK d :=
  fun ctx p r => match p with
    | .measP ps dst => measK (axis ctx ps) dst.reg (ctx.index dst.idx) r
    | .frameP ps => [(r, axis ctx ps)]
    | .meas q dst => measK (axis ctx [⟨q, .z, .q⟩]) .c (ctx.index dst) r
    | _ => other ctx p r

/-- The measurement leaf of `Instrument` (`sourceMeasurement`, with no parent checks) is the Kraus
form of the Pauli-product measurement: a Hermitian involutive axis. -/
theorem krausAlg_measP (axis : Context → List PFactorS → Matrix d d ℂ) (other : AtomK d)
    (ctx : Context) (hherm : ∀ ps, (axis ctx ps)ᴴ = axis ctx ps) (ps : List PFactorS) (dst : CSite)
    (s : State (Density d)) :
    krausAlg (pauliK axis other) ctx (.measP ps dst) s
      = sourceMeasurement ⟨axis ctx ps, [], 0, 0⟩ dst.reg (ctx.index dst.idx) s := by
  simp only [krausAlg, pauliK, applyK, measK, sourceMeasurement, measuredState, List.map_cons,
    List.map_nil, Wires.projHalf_herm _ (hherm ps)]
  rfl

theorem projHalf_comm {M X : Matrix d d ℂ} (h : M * X = X * M) (b : Bool) :
    projHalf M b * X = X * projHalf M b := by
  cases b
  · rw [projHalf_false']
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h]
  · rw [projHalf_true']
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, h]

theorem projHalf_agree {M M' X : Matrix d d ℂ} (h : M' * X = M * X) (b : Bool) :
    projHalf M' b * X = projHalf M b * X := by
  cases b
  · simp only [projHalf_false', smul_mul_assoc, add_mul, one_mul, h]
  · simp only [projHalf_true', smul_mul_assoc, sub_mul, one_mul, h]

/-- A Pauli-product axis commutes with the three operators of the scratch pair. -/
def Comm3 (W : Wires d) (M : Matrix d d ℂ) : Prop :=
  M * W.Z = W.Z * M ∧ M * W.A = W.A * M ∧ M * W.B = W.B * M

theorem forall₂_measK (W : Wires d) {M M' : Matrix d d ℂ} (hc : Comm3 W M)
    (hag : M' * W.P = M * W.P) (reg : CReg) (i : Nat) (r : Recs) :
    List.Forall₂ (KRel W) (measK M reg i r) (measK M' reg i r) := by
  obtain ⟨hZ, hA, hB⟩ := hc
  refine List.Forall₂.cons ⟨rfl, projHalf_comm hZ _, projHalf_comm hA _, projHalf_comm hB _,
    projHalf_agree hag _⟩ (List.Forall₂.cons ⟨rfl, projHalf_comm hZ _, projHalf_comm hA _,
    projHalf_comm hB _, projHalf_agree hag _⟩ List.Forall₂.nil)

theorem forall₂_frame (W : Wires d) {M M' : Matrix d d ℂ} (hc : Comm3 W M)
    (hag : M' * W.P = M * W.P) (r : Recs) :
    List.Forall₂ (KRel W) [(r, M)] [(r, M')] :=
  List.Forall₂.cons ⟨rfl, hc.1, hc.2.1, hc.2.2, hag⟩ List.Forall₂.nil

/-- The properties of the Pauli-product interpretation `axis` that the pass uses, for the cold wire
`c` and the scratch wire `h` of one pair: axes are Hermitian; the five products of the pair are the
operators of `W`; an axis that reads `c` only as `Z` and does not touch `h` commutes with the pair
and, with `Z_c` moved to `Z_h`, agrees with itself on `Z_c Z_h = +1`.  (For `axisMat` these are the
rules for commuting Pauli products on distinct wires.) -/
structure PauliModel (W : Wires d) (axis : Context → List PFactorS → Matrix d d ℂ) (ctx : Context)
    (c h : GExpr) : Prop where
  herm : ∀ ps, (axis ctx ps)ᴴ = axis ctx ps
  zc : axis ctx [⟨c, .z, .q⟩] = W.Z
  zh : axis ctx [⟨h, .z, .q⟩] = W.A
  xh : axis ctx [⟨h, .x, .q⟩] = W.B
  zz : axis ctx [⟨c, .z, .q⟩, ⟨h, .z, .q⟩] = W.Z * W.A
  comm : ∀ ps, ZOnly c ps → Avoids h ps → Comm3 W (axis ctx ps)
  agree : ∀ ps, ZOnly c ps → Avoids h ps →
    axis ctx (ps.map (rwFactor c h)) * W.P = axis ctx ps * W.P

theorem PauliModel.pairAtoms {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {ctx : Context} {c h : GExpr} (hM : PauliModel W axis ctx c h) (other : AtomK d)
    (x0 x1 x2 : GExpr) : PairAtoms W (pauliK axis other) ctx c h x0 x1 x2 :=
  { mx0 := fun r => by simp [pauliK, hM.xh]
    zh := fun r => by simp [pauliK, hM.zh]
    mzz := fun r => by simp [pauliK, hM.zz]
    xh := fun r => by simp [pauliK, hM.xh]
    mx2 := fun r => by simp [pauliK, hM.xh]
    zc := fun r => by simp [pauliK, hM.zc] }

/-- The contract of an atom the Pauli interpretation does not cover (a magic-state rotation, a
preparation, a gadget call): its rewrite's Kraus branches agree with its own on `Z_c Z_h = +1`, its
own commute with the pair, and the rewrite is oblivious to the fresh records. -/
def OtherOK (W : Wires d) (other : AtomK d) (ctx : Context) (c h : GExpr)
    (slot : CReg → Nat → Prop) (p : QParamPPMAST) : Prop :=
  (∀ r, List.Forall₂ (KRel W) (other ctx p r) (other ctx (rewrite c h p) r))
    ∧ Oblivious slot (other ctx (rewrite c h p))

/-- A window the pass may rewrite: `Z`-only reads of `c`, no touch of `h`, no use of the fresh
slots, and every other atom within its contract. -/
def LeafWin (W : Wires d) (other : AtomK d) (ctx : Context) (c h : GExpr)
    (slot : CReg → Nat → Prop) : QParamPPMAST → Prop
  | .nop => True
  | .app a b => LeafWin W other ctx c h slot a ∧ LeafWin W other ctx c h slot b
  | .cond s b => ¬ slot s.reg (ctx.index s.idx) ∧ LeafWin W other ctx c h slot b
  | .condNot s b => ¬ slot s.reg (ctx.index s.idx) ∧ LeafWin W other ctx c h slot b
  | .measP ps dst => ZOnly c ps ∧ Avoids h ps ∧ ¬ slot dst.reg (ctx.index dst.idx)
  | .frameP ps => ZOnly c ps ∧ Avoids h ps
  | .meas q dst => q ≠ h ∧ ¬ slot .c (ctx.index dst)
  | .embed _ _ => False
  | .ite _ _ _ => False
  | .forRange _ _ _ _ => False
  | .forRangeH _ _ _ _ => False
  | .forRangeDown _ _ _ => False
  | p => OtherOK W other ctx c h slot p

theorem oblivious_measK (slot : CReg → Nat → Prop) (M : Matrix d d ℂ) (reg : CReg) (i : Nat)
    (hn : ¬ slot reg i) : Oblivious slot (measK M reg i) := by
  intro r r' hr
  simp only [measK, List.map_cons, List.map_nil]
  have key : ∀ b, writeRec r' reg i b = ovr slot r' (writeRec r reg i b) := by
    intro b
    funext reg' i'
    by_cases hs : slot reg' i'
    · have hne : ¬ (reg' = reg ∧ i' = i) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hs)
      simp [ovr, hs, writeRec, hne]
    · have := hr reg' i' hs
      by_cases he : reg' = reg ∧ i' = i
      · obtain ⟨h1, h2⟩ := he
        subst h1; subst h2
        simp [ovr, writeRec, hn]
      · simp [ovr, hs, writeRec, he, this]
  rw [key false, key true]

theorem oblivious_frame (slot : CReg → Nat → Prop) (M : Matrix d d ℂ) :
    Oblivious slot (fun r => [(r, M)]) := by
  intro r r' hr
  simp [ovr_of_same hr]

theorem leafWin_rewrites {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h : GExpr} (hM : PauliModel W axis ctx c h)
    {slot : CReg → Nat → Prop} {U : QParamPPMAST} (hU : LeafWin W other ctx c h slot U) :
    Rewrites W (pauliK axis other) ctx ctx U (rewrite c h U) := by
  induction U with
  | nop => exact Rewrites.nop
  | app a b iha ihb => exact Rewrites.app (iha hU.1) (ihb hU.2)
  | cond s b ih => exact Rewrites.cond rfl (ih hU.2)
  | condNot s b ih => exact Rewrites.condNot rfl (ih hU.2)
  | measP ps dst =>
      obtain ⟨hz, ha, _⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      exact forall₂_measK W (hM.comm ps hz ha) (hM.agree ps hz ha) _ _ _
  | frameP ps =>
      obtain ⟨hz, ha⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      exact forall₂_frame W (hM.comm ps hz ha) (hM.agree ps hz ha) _
  | meas q dst =>
      obtain ⟨hq, _⟩ := hU
      refine Rewrites.atom trivial (isAtom_rewrite c h _ trivial) fun r => ?_
      have hz : ZOnly c [⟨q, .z, .q⟩] := by intro f hf _ _; simp at hf; subst hf; rfl
      have ha : Avoids h [⟨q, .z, .q⟩] := by intro f hf _; simp at hf; subst hf; exact hq
      have e : [(⟨(if q = c then h else q), .z, .q⟩ : PFactorS)]
          = [(⟨q, .z, .q⟩ : PFactorS)].map (rwFactor c h) := by
        by_cases hqc : q = c <;> simp [rwFactor, hqc]
      show List.Forall₂ (KRel W) (measK (axis ctx [⟨q, .z, .q⟩]) .c (ctx.index dst) r)
        (measK (axis ctx [⟨(if q = c then h else q), .z, .q⟩]) .c (ctx.index dst) r)
      rw [e]
      exact forall₂_measK W (hM.comm _ hz ha) (hM.agree _ hz ha) _ _ _
  | embed off b _ => exact hU.elim
  | ite pr a b _ _ => exact hU.elim
  | forRange v lo hi b _ => exact hU.elim
  | forRangeH v lo hi b _ => exact hU.elim
  | forRangeDown v hi b _ => exact hU.elim
  | gate g =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | rot r =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | call nm args m =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | prepMagic sp dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | ppmRot neg ps e m al ah cl cH =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | frameC r =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | parityC v n src q dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial
  | prepAutoCcz dst =>
      refine Rewrites.atom ?_ ?_ hU.1 <;> first | trivial | exact isAtom_rewrite c h _ trivial

theorem leafWin_obl {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h : GExpr}
    {slot : CReg → Nat → Prop} {U : QParamPPMAST} (hU : LeafWin W other ctx c h slot U) :
    Obl slot (pauliK axis other) ctx (rewrite c h U) := by
  induction U with
  | nop => exact Obl.nop
  | app a b iha ihb => exact Obl.app (iha hU.1) (ihb hU.2)
  | cond s b ih => exact Obl.cond hU.1 (ih hU.2)
  | condNot s b ih => exact Obl.condNot hU.1 (ih hU.2)
  | measP ps dst =>
      obtain ⟨_, _, hs⟩ := hU
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_measK slot _ dst.reg _ hs)
  | frameP ps =>
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_frame slot _)
  | meas q dst =>
      obtain ⟨_, hs⟩ := hU
      exact Obl.atom (isAtom_rewrite c h _ trivial) (oblivious_measK slot _ .c _ hs)
  | embed off b _ => exact hU.elim
  | ite pr a b _ _ => exact hU.elim
  | forRange v lo hi b _ => exact hU.elim
  | forRangeH v lo hi b _ => exact hU.elim
  | forRangeDown v hi b _ => exact hU.elim
  | gate g => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | rot r => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | call nm args m => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | prepMagic sp dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | ppmRot neg ps e m al ah cl cH => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | frameC r => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | parityC v n src q dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial
  | prepAutoCcz dst => refine Obl.atom ?_ hU.2; exact isAtom_rewrite c h _ trivial

/-- **`stream_sound`.**  Let `U` be a window of Pauli-product measurements and frames that reads the
cold wire `c` only as `Z` and does not touch the scratch wire `h` (`LeafWin`), within the contract
of its other atoms, and that does not use the fresh records `c[x0]`, `c[x1]`, `c[x2]`.  Then

    splitZ c h ;; U[Z_c ↦ Z_h] ;; eraseZ c h

is, with the records in `FS` (which contains the three) traced out, `U` followed by the reset of `h`
to `|+⟩`: for every state and every valuation of the other records.  The semantics is the branch
semantics `Instrument.evalBody` over density matrices, whose leaves are the Pauli-product
measurements (`krausAlg_measP` is `Instrument.sourceMeasurement`) and frames. -/
theorem stream_sound {W : Wires d} {axis : Context → List PFactorS → Matrix d d ℂ}
    {other : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hM : PauliModel W axis ctx c h)
    {U : QParamPPMAST} (hU : LeafWin W other ctx c h (slotOf ctx x0 x1 x2) U)
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg (pauliK axis other)) (krausCall (pauliK axis other)) ctx
        (.app (splitAst c h x0 x1) (.app (rewrite c h U) (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg (pauliK axis other)) (krausCall (pauliK axis other))
          ctx U s) rec) :=
  stream_sound_core (hM.pairAtoms other x0 x1 x2) (leafWin_rewrites hM hU) hFS (leafWin_obl hU) s rec

/-- **`stream_sound_call`.**  The same for a gadget call, taken through its contract: the call
`g(args) @ m` has Kraus branches that commute with the scratch pair (it reads `c` only as `Z`:
the callee's spec is `Z`-only on those wires, and it does not touch `h`), the call `g(args') @ m'`
that the pass emits agrees with it on `Z_c Z_h = +1` (the arguments name the scratch wire where
the original names `c`, and every other wire is where it was), and the emitted call does not
use the fresh records.  Then `splitZ ;; g(args') @ m' ;; eraseZ`, with the fresh records traced out,
is `g(args) @ m` followed by the reset. -/
theorem stream_sound_call {W : Wires d} {K : AtomK d} {ctx : Context} {c h x0 x1 x2 : GExpr}
    (hP : PairAtoms W K ctx c h x0 x1 x2) (name : String) (args args' : List GExpr)
    (m m' : MapExpr)
    (hspec : ∀ r, List.Forall₂ (KRel W) (K ctx (.call name args m) r) (K ctx (.call name args' m') r))
    (hobl : Oblivious (slotOf ctx x0 x1 x2) (K ctx (.call name args' m')))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg i, slotOf ctx x0 x1 x2 reg i → FS reg i)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (splitAst c h x0 x1) (.app (.call name args' m') (eraseAst c h x2))) s) rec
      = W.reset (obs FS (evalBody (krausAlg K) (krausCall K) ctx (.call name args m) s) rec) :=
  stream_sound_core hP
    (Rewrites.atom (p := QParamPPMAST.call name args m) (p' := QParamPPMAST.call name args' m')
      trivial trivial hspec)
    hFS (Obl.atom (p := QParamPPMAST.call name args' m') trivial hobl) s rec

end Pauli


/-! ## §7. Several scratch pairs

The call-level pass splits every cold wire of the callee's pattern into its own scratch wire: the
pairs `(c_i, h_i)` are on different wires, so the operators of different pairs commute (`Indep`).
The composite of the `n` splits, the middle, and the `n` erases is `U` followed by the `n` resets.
This section is the algebra (`coreN`); `stream_sound_loop` below runs it on the loops the pass
emits. -/

section Several

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem sand_comm {K L : Matrix d d ℂ} (h : K * L = L * K) (Y : Matrix d d ℂ) :
    sand K (sand L Y) = sand L (sand K Y) := by
  rw [← sand_mul, ← sand_mul, h]

namespace Wires

variable (W W' : Wires d)

/-- The split channel of one pair, summed over its four outcomes. -/
noncomputable def sigma (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ b0 : Bool, ∑ b1 : Bool, sand (W.splitK b0 b1) Y

/-- The erase channel of one pair, summed over its two outcomes. -/
noncomputable def eps (Y : Matrix d d ℂ) : Matrix d d ℂ := ∑ b : Bool, sand (W.eraseK b) Y

theorem reset_eq (Y : Matrix d d ℂ) : W.reset Y = sand W.Pi0 (Y + sand W.A Y) := by
  simp [reset, sand, W.Pi0_herm, W.herm_A, mul_assoc]

/-- `core`, in the channels. -/
theorem core' (K K' ρ : Matrix d d ℂ) (hZ : K * W.Z = W.Z * K) (hA : K * W.A = W.A * K)
    (hB : K * W.B = W.B * K) (hP : K' * W.P = K * W.P) :
    W.eps (sand K' (W.sigma ρ)) = W.reset (sand K ρ) :=
  W.core K K' ρ hZ hA hB hP

theorem sigma_add (X Y : Matrix d d ℂ) : W.sigma (X + Y) = W.sigma X + W.sigma Y := by
  simp only [sigma, sand_add, Finset.sum_add_distrib]

theorem sigma_zero : W.sigma 0 = 0 := by simp [sigma, sand_zero]

theorem eps_add (X Y : Matrix d d ℂ) : W.eps (X + Y) = W.eps X + W.eps Y := by
  simp only [eps, sand_add, Finset.sum_add_distrib]

theorem eps_zero : W.eps 0 = 0 := by simp [eps, sand_zero]

/-- The operators of `W'` commute with those of `W`. -/
structure Indep : Prop where
  zz : W.Z * W'.Z = W'.Z * W.Z
  za : W.Z * W'.A = W'.A * W.Z
  zb : W.Z * W'.B = W'.B * W.Z
  az : W.A * W'.Z = W'.Z * W.A
  aa : W.A * W'.A = W'.A * W.A
  ab : W.A * W'.B = W'.B * W.A
  bz : W.B * W'.Z = W'.Z * W.B
  ba : W.B * W'.A = W'.A * W.B
  bb : W.B * W'.B = W'.B * W.B

variable {W W'}

theorem Indep.symm (h : W.Indep W') : W'.Indep W :=
  ⟨h.zz.symm, h.az.symm, h.bz.symm, h.za.symm, h.aa.symm, h.ba.symm, h.zb.symm, h.ab.symm,
    h.bb.symm⟩

end Wires

/-! ### Operators derived from a pair commute with whatever commutes with the pair -/

theorem commute_corr {X M : Matrix d d ℂ} (h : Commute X M) (b : Bool) :
    Commute X (Wires.corr M b) := by
  cases b
  · exact Commute.one_right X
  · exact h

theorem commute_projHalf {X M : Matrix d d ℂ} (h : Commute X M) (b : Bool) :
    Commute X (projHalf M b) := by
  cases b
  · rw [projHalf_false']; exact ((Commute.one_right X).add_right h).smul_right _
  · rw [projHalf_true']; exact ((Commute.one_right X).sub_right h).smul_right _

theorem commute_splitK (W : Wires d) {X : Matrix d d ℂ} (hZ : Commute X W.Z) (hA : Commute X W.A)
    (hB : Commute X W.B) (b0 b1 : Bool) : Commute X (W.splitK b0 b1) := by
  rw [Wires.splitK_def]
  exact ((commute_corr hB b1).mul_right (commute_projHalf (hZ.mul_right hA) b1)).mul_right
    ((commute_corr hA b0).mul_right (commute_projHalf hB b0))

theorem commute_eraseK (W : Wires d) {X : Matrix d d ℂ} (hZ : Commute X W.Z) (hA : Commute X W.A)
    (hB : Commute X W.B) (b : Bool) : Commute X (W.eraseK b) := by
  unfold Wires.eraseK
  exact (commute_corr (hA.mul_right hZ) b).mul_right (commute_projHalf hB b)

/-- Each operator derived from `W` commutes with the three base operators of an independent `W'`. -/
theorem Wires.Indep.base_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 : Bool) :
    Commute (W.splitK b0 b1) W'.Z ∧ Commute (W.splitK b0 b1) W'.A ∧ Commute (W.splitK b0 b1) W'.B :=
  ⟨(commute_splitK W h.zz.symm h.az.symm h.bz.symm b0 b1).symm,
   (commute_splitK W h.za.symm h.aa.symm h.ba.symm b0 b1).symm,
   (commute_splitK W h.zb.symm h.ab.symm h.bb.symm b0 b1).symm⟩

theorem Wires.Indep.base_eraseK {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.Z ∧ Commute (W.eraseK b) W'.A ∧ Commute (W.eraseK b) W'.B :=
  ⟨(commute_eraseK W h.zz.symm h.az.symm h.bz.symm b).symm,
   (commute_eraseK W h.za.symm h.aa.symm h.ba.symm b).symm,
   (commute_eraseK W h.zb.symm h.ab.symm h.bb.symm b).symm⟩

theorem Wires.Indep.base_P {W W' : Wires d} (h : W.Indep W') :
    Commute W.P W'.Z ∧ Commute W.P W'.A ∧ Commute W.P W'.B :=
  ⟨(W.commute_P_of h.zz.symm h.az.symm).symm, (W.commute_P_of h.za.symm h.aa.symm).symm,
   (W.commute_P_of h.zb.symm h.ab.symm).symm⟩

theorem Wires.Indep.base_Pi0 {W W' : Wires d} (h : W.Indep W') :
    Commute W.Pi0 W'.Z ∧ Commute W.Pi0 W'.A ∧ Commute W.Pi0 W'.B :=
  ⟨(W.commute_Pi0_of h.bz.symm).symm, (W.commute_Pi0_of h.ba.symm).symm,
   (W.commute_Pi0_of h.bb.symm).symm⟩

theorem Wires.Indep.splitK_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 b0' b1' : Bool) :
    Commute (W.splitK b0 b1) (W'.splitK b0' b1') := by
  obtain ⟨hZ, hA, hB⟩ := h.base_splitK b0 b1
  exact commute_splitK W' hZ hA hB b0' b1'

theorem Wires.Indep.P_splitK {W W' : Wires d} (h : W.Indep W') (b0 b1 : Bool) :
    Commute W.P (W'.splitK b0 b1) := by
  obtain ⟨hZ, hA, hB⟩ := h.base_P
  exact commute_splitK W' hZ hA hB b0 b1

theorem Wires.Indep.P_P {W W' : Wires d} (h : W.Indep W') : Commute W.P W'.P := by
  obtain ⟨hZ, hA, _⟩ := h.base_P
  exact W'.commute_P_of hZ hA

theorem Wires.Indep.eraseK_Pi0 {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.Pi0 := by
  obtain ⟨_, _, hB⟩ := h.base_eraseK b
  exact W'.commute_Pi0_of hB

theorem Wires.Indep.eraseK_A {W W' : Wires d} (h : W.Indep W') (b : Bool) :
    Commute (W.eraseK b) W'.A := (h.base_eraseK b).2.1

theorem Wires.Indep.Pi0_Pi0 {W W' : Wires d} (h : W.Indep W') : Commute W.Pi0 W'.Pi0 := by
  obtain ⟨_, _, hB⟩ := h.base_Pi0
  exact W'.commute_Pi0_of hB

theorem Wires.Indep.Pi0_A {W W' : Wires d} (h : W.Indep W') : Commute W.Pi0 W'.A :=
  h.base_Pi0.2.1

theorem Wires.Indep.A_Pi0 {W W' : Wires d} (h : W.Indep W') : Commute W.A W'.Pi0 :=
  (h.symm.Pi0_A).symm

theorem Wires.Indep.A_A {W W' : Wires d} (h : W.Indep W') : Commute W.A W'.A := h.aa

/-! ### The channels of independent pairs commute -/

theorem Wires.sigma_sum {ι : Type*} (W : Wires d) (s : Finset ι) (f : ι → Matrix d d ℂ) :
    W.sigma (∑ i ∈ s, f i) = ∑ i ∈ s, W.sigma (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.sigma_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, W.sigma_add, ih]

theorem Wires.sigma_sand_comm (W : Wires d) {M : Matrix d d ℂ}
    (h : ∀ b0 b1, M * W.splitK b0 b1 = W.splitK b0 b1 * M) (X : Matrix d d ℂ) :
    W.sigma (sand M X) = sand M (W.sigma X) := by
  have key : ∀ b0 b1, sand (W.splitK b0 b1) (sand M X) = sand M (sand (W.splitK b0 b1) X) :=
    fun b0 b1 => (sand_comm (h b0 b1) X).symm
  simp only [Wires.sigma, key, sand_sum]

theorem Wires.sigma_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.sigma (W'.sigma Y) = W'.sigma (W.sigma Y) := by
  show W.sigma (∑ b0 : Bool, ∑ b1 : Bool, sand (W'.splitK b0 b1) Y)
    = ∑ b0 : Bool, ∑ b1 : Bool, sand (W'.splitK b0 b1) (W.sigma Y)
  simp only [Wires.sigma_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  exact W.sigma_sand_comm (fun b0' b1' => (h.splitK_splitK b0' b1' b0 b1).symm.eq) Y

theorem Wires.eps_sand_comm (W : Wires d) {M : Matrix d d ℂ}
    (h : ∀ b, M * W.eraseK b = W.eraseK b * M) (X : Matrix d d ℂ) :
    W.eps (sand M X) = sand M (W.eps X) := by
  have key : ∀ b, sand (W.eraseK b) (sand M X) = sand M (sand (W.eraseK b) X) :=
    fun b => (sand_comm (h b) X).symm
  simp only [Wires.eps, key, sand_sum]

theorem Wires.eps_reset_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.eps (W'.reset Y) = W'.reset (W.eps Y) := by
  rw [Wires.reset_eq, Wires.reset_eq,
    W.eps_sand_comm (fun b => (h.eraseK_Pi0 b).symm.eq), W.eps_add,
    W.eps_sand_comm (fun b => (h.eraseK_A b).symm.eq)]

theorem Wires.reset_sand_comm (W : Wires d) {M : Matrix d d ℂ} (hP : M * W.Pi0 = W.Pi0 * M)
    (hA : M * W.A = W.A * M) (X : Matrix d d ℂ) :
    W.reset (sand M X) = sand M (W.reset X) := by
  rw [Wires.reset_eq, Wires.reset_eq, sand_comm hA.symm X, ← sand_add, sand_comm hP.symm]

theorem Wires.reset_comm {W W' : Wires d} (h : W.Indep W') (Y : Matrix d d ℂ) :
    W.reset (W'.reset Y) = W'.reset (W.reset Y) := by
  rw [W'.reset_eq Y, W.reset_sand_comm h.Pi0_Pi0.eq.symm h.A_Pi0.eq.symm, W.reset_add,
    W.reset_sand_comm h.Pi0_A.eq.symm h.aa.symm, W'.reset_eq (W.reset Y)]

/-! ### Runs over a list of pairs -/

variable (W : Nat → Wires d)

/-- The split channels of the pairs `is`, the first of the list applied first. -/
noncomputable def sigmaRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => sigmaRun is ((W i).sigma Y)

/-- The erase channels. -/
noncomputable def epsRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => epsRun is ((W i).eps Y)

/-- The resets. -/
noncomputable def resetRun : List Nat → Matrix d d ℂ → Matrix d d ℂ
  | [], Y => Y
  | i :: is, Y => resetRun is ((W i).reset Y)

/-- The product of the projectors `Z_c Z_h = +1` of the pairs. -/
noncomputable def pallRun : List Nat → Matrix d d ℂ
  | [] => 1
  | i :: is => (W i).P * pallRun is

/-- The pairs `is` are distinct and independent. -/
structure Family (is : List Nat) : Prop where
  nodup : is.Nodup
  indep : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → (W i).Indep (W j)

variable {W}

theorem Family.tail {i : Nat} {is : List Nat} (h : Family W (i :: is)) : Family W is :=
  ⟨(List.nodup_cons.mp h.nodup).2,
   fun a ha b hb hab => h.indep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab⟩

theorem Family.head_notin {i : Nat} {is : List Nat} (h : Family W (i :: is)) : i ∉ is :=
  (List.nodup_cons.mp h.nodup).1

theorem Family.head_indep {i : Nat} {is : List Nat} (h : Family W (i :: is)) :
    ∀ j ∈ is, (W i).Indep (W j) := fun j hj =>
  h.indep i (List.mem_cons_self) j (List.mem_cons_of_mem _ hj)
    (fun hij => h.head_notin (hij ▸ hj))

theorem sigmaRun_nil (Y : Matrix d d ℂ) : sigmaRun W [] Y = Y := by simp only [sigmaRun]

theorem sigmaRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    sigmaRun W (j :: is) Y = sigmaRun W is ((W j).sigma Y) := by simp only [sigmaRun]

theorem epsRun_nil (Y : Matrix d d ℂ) : epsRun W [] Y = Y := by simp only [epsRun]

theorem epsRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    epsRun W (j :: is) Y = epsRun W is ((W j).eps Y) := by simp only [epsRun]

theorem resetRun_nil (Y : Matrix d d ℂ) : resetRun W [] Y = Y := by simp only [resetRun]

theorem resetRun_cons (j : Nat) (is : List Nat) (Y : Matrix d d ℂ) :
    resetRun W (j :: is) Y = resetRun W is ((W j).reset Y) := by simp only [resetRun]

theorem pallRun_nil : pallRun W [] = 1 := by simp only [pallRun]

theorem pallRun_cons (j : Nat) (is : List Nat) : pallRun W (j :: is) = (W j).P * pallRun W is := by
  simp only [pallRun]

theorem sigmaRun_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).sigma (sigmaRun W is Y) = sigmaRun W is ((W i).sigma Y)
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hI, Y => by
      rw [sigmaRun_cons, sigmaRun_cons,
        sigmaRun_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y),
        Wires.sigma_comm (hI j List.mem_cons_self)]

theorem epsRun_reset_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).reset (epsRun W is Y) = epsRun W is ((W i).reset Y)
  | [], _, Y => by rw [epsRun_nil, epsRun_nil]
  | j :: is, hI, Y => by
      rw [epsRun_cons, epsRun_cons,
        epsRun_reset_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).eps Y),
        Wires.eps_reset_comm (hI j List.mem_cons_self).symm]

theorem resetRun_comm {i : Nat} :
    ∀ {is : List Nat}, (∀ j ∈ is, (W i).Indep (W j)) → ∀ (Y : Matrix d d ℂ),
      (W i).reset (resetRun W is Y) = resetRun W is ((W i).reset Y)
  | [], _, Y => by rw [resetRun_nil, resetRun_nil]
  | j :: is, hI, Y => by
      rw [resetRun_cons, resetRun_cons,
        resetRun_comm (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ((W j).reset Y),
        Wires.reset_comm (hI j List.mem_cons_self).symm]

/-! ### Support of the split, and the replacement of `K'` by `K` -/

theorem Wires.sigma_mul_left (W : Wires d) {X : Matrix d d ℂ}
    (h : ∀ b0 b1, X * W.splitK b0 b1 = W.splitK b0 b1 * X) (Y : Matrix d d ℂ) :
    W.sigma (X * Y) = X * W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  calc W.splitK b0 b1 * (X * Y) * (W.splitK b0 b1)ᴴ
      = (W.splitK b0 b1 * X) * Y * (W.splitK b0 b1)ᴴ := by simp only [mul_assoc]
    _ = (X * W.splitK b0 b1) * Y * (W.splitK b0 b1)ᴴ := by rw [← h b0 b1]
    _ = X * (W.splitK b0 b1 * Y * (W.splitK b0 b1)ᴴ) := by simp only [mul_assoc]

theorem Wires.sigma_mul_right (W : Wires d) {X : Matrix d d ℂ} (hX : Xᴴ = X)
    (h : ∀ b0 b1, X * W.splitK b0 b1 = W.splitK b0 b1 * X) (Y : Matrix d d ℂ) :
    W.sigma (Y * X) = W.sigma Y * X := by
  simp only [Wires.sigma, sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  calc W.splitK b0 b1 * (Y * X) * (W.splitK b0 b1)ᴴ
      = W.splitK b0 b1 * Y * (X * (W.splitK b0 b1)ᴴ) := by simp only [mul_assoc]
    _ = W.splitK b0 b1 * Y * ((W.splitK b0 b1)ᴴ * X) := by
          rw [comm_conjTranspose hX (h b0 b1).symm]
    _ = W.splitK b0 b1 * Y * (W.splitK b0 b1)ᴴ * X := by simp only [mul_assoc]

theorem Wires.P_sigma (W : Wires d) (Y : Matrix d d ℂ) : W.P * W.sigma Y = W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  rw [← mul_assoc, ← mul_assoc, W.P_mul_splitK]

theorem Wires.sigma_P (W : Wires d) (Y : Matrix d d ℂ) : W.sigma Y * W.P = W.sigma Y := by
  simp only [Wires.sigma, sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  have h : (W.splitK b0 b1)ᴴ * W.P = (W.splitK b0 b1)ᴴ := by
    have := congrArg Matrix.conjTranspose (W.P_mul_splitK b0 b1)
    simpa [Matrix.conjTranspose_mul, W.P_herm] using this
  rw [mul_assoc, h]

theorem sigmaRun_left {X : Matrix d d ℂ} :
    ∀ {is : List Nat}, (∀ j ∈ is, ∀ b0 b1, X * (W j).splitK b0 b1 = (W j).splitK b0 b1 * X) →
      ∀ (Y : Matrix d d ℂ), sigmaRun W is (X * Y) = X * sigmaRun W is Y
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hX, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, (W j).sigma_mul_left (hX j List.mem_cons_self),
        sigmaRun_left (fun k hk => hX k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y)]

theorem sigmaRun_right {X : Matrix d d ℂ} (hX : Xᴴ = X) :
    ∀ {is : List Nat}, (∀ j ∈ is, ∀ b0 b1, X * (W j).splitK b0 b1 = (W j).splitK b0 b1 * X) →
      ∀ (Y : Matrix d d ℂ), sigmaRun W is (Y * X) = sigmaRun W is Y * X
  | [], _, Y => by rw [sigmaRun_nil, sigmaRun_nil]
  | j :: is, hY, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, (W j).sigma_mul_right hX (hY j List.mem_cons_self),
        sigmaRun_right hX (fun k hk => hY k (List.mem_cons_of_mem _ hk)) ((W j).sigma Y)]

theorem commute_pallRun {X : Matrix d d ℂ} :
    ∀ {is : List Nat}, (∀ j ∈ is, Commute X (W j).P) → Commute X (pallRun W is)
  | [], _ => by rw [pallRun_nil]; exact Commute.one_right X
  | j :: is, h => by
      rw [pallRun_cons]
      exact (h j List.mem_cons_self).mul_right
        (commute_pallRun (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem pallRun_herm : ∀ {is : List Nat}, Family W is → (pallRun W is)ᴴ = pallRun W is
  | [], _ => by rw [pallRun_nil]; exact Matrix.conjTranspose_one
  | i :: is, hF => by
      rw [pallRun_cons, Matrix.conjTranspose_mul, pallRun_herm hF.tail, (W i).P_herm]
      exact ((commute_pallRun (fun j hj => (hF.head_indep j hj).P_P)).eq).symm

theorem pallRun_sigmaRun_left : ∀ {is : List Nat}, Family W is → ∀ (Y : Matrix d d ℂ),
    pallRun W is * sigmaRun W is Y = sigmaRun W is Y
  | [], _, Y => by rw [pallRun_nil, sigmaRun_nil, one_mul]
  | i :: is, hF, Y => by
      rw [pallRun_cons, sigmaRun_cons, mul_assoc, pallRun_sigmaRun_left hF.tail ((W i).sigma Y),
        ← sigmaRun_left (fun j hj b0 b1 => ((hF.head_indep j hj).P_splitK b0 b1).eq) ((W i).sigma Y),
        (W i).P_sigma Y]

theorem pallRun_sigmaRun_right : ∀ {is : List Nat}, Family W is → ∀ (Y : Matrix d d ℂ),
    sigmaRun W is Y * pallRun W is = sigmaRun W is Y
  | [], _, Y => by rw [pallRun_nil, sigmaRun_nil, mul_one]
  | i :: is, hF, Y => by
      rw [pallRun_cons, sigmaRun_cons, ← mul_assoc,
        ← sigmaRun_right (W i).P_herm (fun j hj b0 b1 => ((hF.head_indep j hj).P_splitK b0 b1).eq)
          ((W i).sigma Y),
        (W i).sigma_P Y, pallRun_sigmaRun_right hF.tail ((W i).sigma Y)]

theorem sand_replace {K K' Pall Y : Matrix d d ℂ} (hH : Pallᴴ = Pall) (hL : Pall * Y = Y)
    (hR : Y * Pall = Y) (hP : K' * Pall = K * Pall) : sand K' Y = sand K Y := by
  have e1 : K' * Y = K * Y := by
    calc K' * Y = K' * (Pall * Y) := by rw [hL]
      _ = (K' * Pall) * Y := by rw [mul_assoc]
      _ = (K * Pall) * Y := by rw [hP]
      _ = K * (Pall * Y) := by rw [mul_assoc]
      _ = K * Y := by rw [hL]
  have hh : Pall * K'ᴴ = Pall * Kᴴ := by
    have := congrArg Matrix.conjTranspose hP
    simpa [Matrix.conjTranspose_mul, hH] using this
  have e2 : Y * K'ᴴ = Y * Kᴴ := by
    calc Y * K'ᴴ = (Y * Pall) * K'ᴴ := by rw [hR]
      _ = Y * (Pall * K'ᴴ) := by rw [mul_assoc]
      _ = Y * (Pall * Kᴴ) := by rw [hh]
      _ = (Y * Pall) * Kᴴ := by rw [mul_assoc]
      _ = Y * Kᴴ := by rw [hR]
  unfold sand
  rw [mul_assoc, e2, ← mul_assoc, e1]

/-- The composite of the `n` splits, `K`, and the `n` erases, with every operator of the middle
commuting with the pairs: `K` followed by the `n` resets. -/
theorem coreN_same : ∀ {is : List Nat}, Family W is → ∀ (K ρ : Matrix d d ℂ),
    (∀ i ∈ is, K * (W i).Z = (W i).Z * K ∧ K * (W i).A = (W i).A * K ∧ K * (W i).B = (W i).B * K) →
      epsRun W is (sand K (sigmaRun W is ρ)) = resetRun W is (sand K ρ)
  | [], _, K, ρ, _ => by rw [sigmaRun_nil, epsRun_nil, resetRun_nil]
  | i :: is, hF, K, ρ, hK => by
      have hi := hK i List.mem_cons_self
      rw [sigmaRun_cons, epsRun_cons, resetRun_cons,
        ← sigmaRun_comm hF.head_indep ρ,
        (W i).core' K K (sigmaRun W is ρ) hi.1 hi.2.1 hi.2.2 rfl,
        ← epsRun_reset_comm hF.head_indep (sand K (sigmaRun W is ρ)),
        coreN_same hF.tail K ρ (fun j hj => hK j (List.mem_cons_of_mem _ hj)),
        resetRun_comm hF.head_indep (sand K ρ)]

/-- **`coreN`.**  `K` commutes with the operators of every pair, and `K'` agrees with it on the
intersection of the supports `Z_c Z_h = +1`: `splits ;; K' ;; erases` is `K` followed by the resets. -/
theorem coreN {is : List Nat} (hF : Family W is) (K K' ρ : Matrix d d ℂ)
    (hK : ∀ i ∈ is, K * (W i).Z = (W i).Z * K ∧ K * (W i).A = (W i).A * K ∧
      K * (W i).B = (W i).B * K)
    (hP : K' * pallRun W is = K * pallRun W is) :
    epsRun W is (sand K' (sigmaRun W is ρ)) = resetRun W is (sand K ρ) := by
  rw [sand_replace (pallRun_herm hF) (pallRun_sigmaRun_left hF ρ) (pallRun_sigmaRun_right hF ρ) hP]
  exact coreN_same hF K ρ hK


end Several


/-! ## §8. The theorem for any split and erase windows

`stream_sound_core` is about the windows `splitAst` and `eraseAst` of one pair.  The same proof
holds for any split window `Spl` and erase window `Ers` whose Kraus branches have the shape the
proof uses (`Protocol`): the sum of the split's branches is a channel `σ` independent of the
records, the split writes only the fresh slots, and the erase is a channel `ε` that writes only
the slots traced out.  The contract relation `KR` between the original and the rewritten Kraus
branches is any relation closed under sequencing with `ε ∘ K' ∘ σ = R ∘ K`. -/

section Abstract

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem allAtoms_winL : ∀ (p : QParamPPMAST), AllAtoms (fun _ => True) p → WinL p
  | .nop, _ => trivial
  | .app a b, ⟨ha, hb⟩ => ⟨allAtoms_winL a ha, allAtoms_winL b hb⟩
  | .cond _ b, hb => allAtoms_winL b hb
  | .embed _ _, hp => hp.elim
  | .ite _ _ _, hp => hp.elim
  | .forRange _ _ _ _, hp => hp.elim
  | .forRangeH _ _ _ _, hp => hp.elim
  | .forRangeDown _ _ _, hp => hp.elim
  | .gate g, _ => trivial
  | .rot r, _ => trivial
  | .meas q c, _ => trivial
  | .measP P dst, _ => trivial
  | .frameP P, _ => trivial
  | .call nm args m, _ => trivial
  | .prepMagic sp dst, _ => trivial
  | .ppmRot neg ps e m al ah cl ch, _ => trivial
  | .frameC r, _ => trivial
  | .parityC v n src q dst, _ => trivial
  | .prepAutoCcz dst, _ => trivial
  | .condNot _ b, hb => allAtoms_winL b hb

/-- The window `U'` rewrites the window `U` up to the contract relation `KR`. -/
inductive RewritesR (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) (K : AtomK d)
    (ctx ctx' : Context) : QParamPPMAST → QParamPPMAST → Prop
  | nop : RewritesR KR K ctx ctx' .nop .nop
  | app {a a' b b' : QParamPPMAST} : RewritesR KR K ctx ctx' a a' → RewritesR KR K ctx ctx' b b' →
      RewritesR KR K ctx ctx' (.app a b) (.app a' b')
  | cond {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      RewritesR KR K ctx ctx' b b' → RewritesR KR K ctx ctx' (.cond c b) (.cond c b')
  | condNot {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      RewritesR KR K ctx ctx' b b' → RewritesR KR K ctx ctx' (.condNot c b) (.condNot c b')
  | atom {p p' : QParamPPMAST} : IsAtom p → IsAtom p' →
      (∀ r, List.Forall₂ KR (K ctx p r) (K ctx' p' r)) → RewritesR KR K ctx ctx' p p'

theorem RewritesR.window {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop} {K : AtomK d}
    {ctx ctx' : Context} {U U' : QParamPPMAST} (h : RewritesR KR K ctx ctx' U U') :
    AllAtoms (fun _ => True) U ∧ AllAtoms (fun _ => True) U' := by
  induction h with
  | nop => exact ⟨trivial, trivial⟩
  | app _ _ iha ihb => exact ⟨⟨iha.1, ihb.1⟩, ⟨iha.2, ihb.2⟩⟩
  | cond _ _ ih => exact ih
  | condNot _ _ ih => exact ih
  | atom hp hp' _ => exact ⟨allAtoms_of_atom _ hp, allAtoms_of_atom _ hp'⟩

/-- The contract relation is closed under sequencing and keeps the records. -/
structure RelOK (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) : Prop where
  recs : ∀ x y, KR x y → x.1 = y.1
  one : ∀ r, KR (r, 1) (r, 1)
  mul : ∀ x y x' y', KR x y → KR x' y' → KR (x'.1, x'.2 * x.2) (y'.1, y'.2 * y.2)

theorem kraus_relR {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop} (hKR : RelOK KR)
    {K : AtomK d} {ctx ctx' : Context} {U U' : QParamPPMAST}
    (h : RewritesR KR K ctx ctx' U U') (r : Recs) :
    List.Forall₂ KR (kraus K ctx U r) (kraus K ctx' U' r) := by
  induction h generalizing r with
  | nop => exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
  | @app a a' b b' ha hb iha ihb =>
      simp only [kraus]
      refine forall₂_flatMap (iha r) ?_
      intro q q' hq
      rw [← hKR.recs q q' hq]
      exact forall₂_map (ihb q.1) fun x y hxy => hKR.mul q q' x y hq hxy
  | @cond c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact ih r
      · exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
  | @condNot c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
      · exact ih r
  | atom hp hp' hat =>
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx' _ hp']
      exact hat r

/-- A scratch protocol: the split window, the erase window, their channels `σ`, `ε`, the reset
`R`, and the contract relation `KR`, for the records `slot` (traced out in `FS`). -/
structure Protocol (K : AtomK d) (ctx : Context) (slot FS : CReg → Nat → Prop)
    (Spl Ers : QParamPPMAST) (σ ε R : Matrix d d ℂ → Matrix d d ℂ)
    (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) : Prop where
  spl_win : WinL Spl
  ers_win : WinL Ers
  spl_sum : ∀ r Y, ((kraus K ctx Spl r).map fun q => sand q.2 Y).sum = σ Y
  spl_same : ∀ r, ∀ q ∈ kraus K ctx Spl r, Same slot r q.1
  ers_osum : ∀ r2 Y rec, osum FS (kraus K ctx Ers r2) Y rec = if Same FS r2 rec then ε Y else 0
  ε_add : ∀ X Y, ε (X + Y) = ε X + ε Y
  R_add : ∀ X Y, R (X + Y) = R X + R Y
  R_zero : R 0 = 0
  rel : RelOK KR
  core : ∀ x y, KR x y → ∀ ρ, ε (sand y.2 (σ ρ)) = R (sand x.2 ρ)

section ProtocolFacts

variable {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop} {Spl Ers : QParamPPMAST}
  {σ ε R : Matrix d d ℂ → Matrix d d ℂ} {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}

theorem Protocol.ε_zero (P : Protocol K ctx slot FS Spl Ers σ ε R KR) : ε 0 = 0 := by
  have h := P.ε_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem Protocol.R_listSum (P : Protocol K ctx slot FS Spl Ers σ ε R KR)
    (l : List (Matrix d d ℂ)) : R l.sum = (l.map R).sum := by
  induction l with
  | nil => simp [P.R_zero]
  | cons x xs ih => simp [P.R_add, ih]

theorem Protocol.R_ite (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (p : Prop) [Decidable p]
    (X : Matrix d d ℂ) : R (if p then X else 0) = if p then R X else 0 := by
  split_ifs <;> simp [P.R_zero]

end ProtocolFacts

theorem sum_map_additive (T : Matrix d d ℂ → Matrix d d ℂ) (hadd : ∀ X Y, T (X + Y) = T X + T Y)
    (hzero : T 0 = 0) {α : Type*} (l : List α) (f : α → Matrix d d ℂ) :
    (l.map fun x => T (f x)).sum = T (l.map f).sum := by
  induction l with
  | nil => simp [hzero]
  | cons x xs ih => simp [hadd, ih]

theorem mid_osum_abs {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop}
    {Spl Ers : QParamPPMAST} {σ ε R : Matrix d d ℂ → Matrix d d ℂ}
    {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}
    (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (hFS : ∀ reg i, slot reg i → FS reg i)
    {U' : QParamPPMAST} (hobl : Obl slot K ctx U') (r R' : Recs) (hR : Same slot r R')
    (ρ1 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app U' Ers) R') ρ1 rec
      = ((kraus K ctx U' r).map fun q => if Same FS q.1 rec then ε (sand q.2 ρ1) else 0).sum := by
  rw [osum_app, kraus_oblivious hobl r R' hR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp, P.ers_osum, same_ovr_iff hFS]

/-- **The theorem for a protocol.** -/
theorem stream_sound_abs {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop}
    {Spl Ers : QParamPPMAST} {σ ε R : Matrix d d ℂ → Matrix d d ℂ}
    {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}
    (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (hFS : ∀ reg i, slot reg i → FS reg i)
    {U U' : QParamPPMAST} (hrew : RewritesR KR K ctx ctx U U') (hobl : Obl slot K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx (.app Spl (.app U' Ers)) s) rec
      = R (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) := by
  obtain ⟨hU, hU'⟩ := hrew.window
  have hcomp : WinL (.app Spl (.app U' Ers)) :=
    ⟨P.spl_win, allAtoms_winL _ hU', P.ers_win⟩
  rw [evalBody_krausL K _ hcomp ctx s, evalBody_krausL K U (allAtoms_winL _ hU) ctx s,
    obs_applyK, obs_applyK]
  generalize s.records = r
  generalize s.quantum = ρ
  set T : Matrix d d ℂ → Matrix d d ℂ := fun ρ1 =>
    ((kraus K ctx U' r).map fun q =>
      if Same FS q.1 rec then ε (sand q.2 ρ1) else 0).sum with hT
  have hTadd : ∀ X Y, T (X + Y) = T X + T Y := by
    intro X Y
    simp only [hT, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro q _
    split_ifs
    · simp [sand_add, P.ε_add]
    · simp
  have hTzero : T 0 = 0 := by
    simp only [hT, sand_zero, P.ε_zero]
    simp
  rw [osum_app]
  have hstep : ((kraus K ctx Spl r).map fun q =>
        osum FS (kraus K ctx (.app U' Ers) q.1) (sand q.2 ρ) rec)
      = (kraus K ctx Spl r).map fun q => T (sand q.2 ρ) := by
    apply List.map_congr_left
    intro q hq
    exact mid_osum_abs P hFS hobl r q.1 (P.spl_same r q hq) _ rec
  rw [hstep, sum_map_additive T hTadd hTzero, P.spl_sum]
  have hrel := kraus_relR P.rel hrew r
  rw [osum, P.R_listSum, List.map_map]
  simp only [Function.comp_def, P.R_ite]
  refine forall₂_sum_map hrel ?_
  intro p q hpq
  rw [← P.rel.recs p q hpq]
  split_ifs
  · exact P.core p q hpq ρ
  · rfl

end Abstract


/-! ## §9. The loops of the call-level pass

A call window of the pass is `for z < n: splitZ (c_z → h_z) ;; call' ;; for z < n: eraseZ (c_z ← h_z)`:
the pairs `(c_z, h_z)` are on distinct wires, so they are independent (`Family`); the contract of the
call is relative to all of them at once (`KRelN`): it commutes with every pair, and the emitted
call agrees with the original on the intersection of the supports. -/

section Loops

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d] {W : Nat → Wires d}

theorem sigmaRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    sigmaRun W is (X + Y) = sigmaRun W is X + sigmaRun W is Y
  | [], X, Y => by rw [sigmaRun_nil, sigmaRun_nil, sigmaRun_nil]
  | i :: is, X, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, sigmaRun_cons, (W i).sigma_add, sigmaRun_add is]

theorem sigmaRun_zero : ∀ (is : List Nat), sigmaRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [sigmaRun_nil]
  | i :: is => by rw [sigmaRun_cons, (W i).sigma_zero, sigmaRun_zero is]

theorem epsRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    epsRun W is (X + Y) = epsRun W is X + epsRun W is Y
  | [], X, Y => by rw [epsRun_nil, epsRun_nil, epsRun_nil]
  | i :: is, X, Y => by
      rw [epsRun_cons, epsRun_cons, epsRun_cons, (W i).eps_add, epsRun_add is]

theorem epsRun_zero : ∀ (is : List Nat), epsRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [epsRun_nil]
  | i :: is => by rw [epsRun_cons, (W i).eps_zero, epsRun_zero is]

theorem resetRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    resetRun W is (X + Y) = resetRun W is X + resetRun W is Y
  | [], X, Y => by rw [resetRun_nil, resetRun_nil, resetRun_nil]
  | i :: is, X, Y => by
      rw [resetRun_cons, resetRun_cons, resetRun_cons, (W i).reset_add, resetRun_add is]

theorem resetRun_zero : ∀ (is : List Nat), resetRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [resetRun_nil]
  | i :: is => by rw [resetRun_cons, (W i).reset_zero, resetRun_zero is]

/-- The sum over a Kraus list of the quadratic maps. -/
noncomputable def ksum (L : KList d) (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  (L.map fun q => sand q.2 Y).sum

theorem ksum_flatMap {α : Type*} (l : List α) (f : α → KList d) (Y : Matrix d d ℂ) :
    ksum (l.flatMap f) Y = (l.map fun x => ksum (f x) Y).sum := by
  induction l with
  | nil => simp [ksum]
  | cons x xs ih => simp [List.flatMap_cons, ksum, List.map_append] at ih ⊢; rw [ih]

theorem ksum_comp (q : Recs × Matrix d d ℂ) (M : KList d) (Y : Matrix d d ℂ) :
    ksum (M.map fun q' => (q'.1, q'.2 * q.2)) Y = ksum M (sand q.2 Y) := by
  simp [ksum, List.map_map, Function.comp_def, sand_mul]

theorem krausRun_sum {f : Nat → Recs → KList d} :
    ∀ (is : List Nat), (∀ i ∈ is, ∀ r Z, ksum (f i r) Z = (W i).sigma Z) →
      ∀ (r : Recs) (Y : Matrix d d ℂ), ksum (krausRun f is r) Y = sigmaRun W is Y
  | [], _, r, Y => by simp [krausRun, ksum, sigmaRun_nil, sand_one]
  | i :: is, hf, r, Y => by
      rw [sigmaRun_cons]
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e, ksum_flatMap]
      simp only [ksum_comp]
      have ih : ∀ q : Recs × Matrix d d ℂ, ksum (krausRun f is q.1) (sand q.2 Y)
          = sigmaRun W is (sand q.2 Y) :=
        fun q => krausRun_sum is (fun j hj => hf j (List.mem_cons_of_mem _ hj)) q.1 _
      simp only [ih]
      have h := sum_map_additive (sigmaRun W is) (sigmaRun_add is) (sigmaRun_zero is) (f i r)
        (fun q => sand q.2 Y)
      rw [h]
      congr 1
      exact hf i List.mem_cons_self r Y

theorem krausRun_same {slot : CReg → Nat → Prop} {f : Nat → Recs → KList d} :
    ∀ (is : List Nat), (∀ i ∈ is, ∀ r, ∀ q ∈ f i r, Same slot r q.1) →
      ∀ (r : Recs), ∀ q ∈ krausRun f is r, Same slot r q.1
  | [], _, r, q, hq => by
      simp only [krausRun, List.mem_singleton] at hq
      subst hq; exact same_refl _ _
  | i :: is, hf, r, q, hq => by
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e] at hq
      obtain ⟨q0, hq0, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hq
      exact same_trans (hf i List.mem_cons_self r q0 hq0)
        (krausRun_same is (fun j hj => hf j (List.mem_cons_of_mem _ hj)) q0.1 q1 hq1)

theorem osum_krausRun {FS : CReg → Nat → Prop} {f : Nat → Recs → KList d} :
    ∀ (is : List Nat),
      (∀ i ∈ is, ∀ r Z rec, osum FS (f i r) Z rec = if Same FS r rec then (W i).eps Z else 0) →
      (∀ i ∈ is, ∀ r, ∀ q ∈ f i r, ∀ rec, Same FS q.1 rec ↔ Same FS r rec) →
      (∀ i ∈ is, ∀ r Z, ksum (f i r) Z = (W i).eps Z) →
      ∀ (r : Recs) (Y : Matrix d d ℂ) (rec : Recs),
        osum FS (krausRun f is r) Y rec = if Same FS r rec then epsRun W is Y else 0
  | [], _, _, _, r, Y, rec => by
      simp [krausRun, osum, epsRun_nil, sand]
  | i :: is, ho, hs, hk, r, Y, rec => by
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e, osum_flatMap]
      simp only [osum_comp]
      have ih : ∀ q ∈ f i r, osum FS (krausRun f is q.1) (sand q.2 Y) rec
          = if Same FS r rec then epsRun W is (sand q.2 Y) else 0 := by
        intro q hq
        rw [osum_krausRun is (fun j hj => ho j (List.mem_cons_of_mem _ hj))
          (fun j hj => hs j (List.mem_cons_of_mem _ hj)) (fun j hj => hk j (List.mem_cons_of_mem _ hj))
          q.1 _ rec]
        simp only [hs i List.mem_cons_self r q hq rec]
      rw [List.map_congr_left ih, epsRun_cons]
      by_cases hr : Same FS r rec
      · simp only [hr, if_true]
        have h := sum_map_additive (epsRun W is) (epsRun_add is) (epsRun_zero is) (f i r)
          (fun q => sand q.2 Y)
        rw [h]
        congr 1
        exact hk i List.mem_cons_self r Y
      · simp [hr]

/-- The contract relation of a call against `n` pairs at once. -/
structure KRelN (W : Nat → Wires d) (is : List Nat) (x y : Recs × Matrix d d ℂ) : Prop where
  recs : x.1 = y.1
  comm : ∀ i ∈ is, x.2 * (W i).Z = (W i).Z * x.2 ∧ x.2 * (W i).A = (W i).A * x.2 ∧
    x.2 * (W i).B = (W i).B * x.2
  agree : y.2 * pallRun W is = x.2 * pallRun W is

theorem KRelN.relOK (is : List Nat) : RelOK (KRelN W is) where
  recs := fun x y h => h.recs
  one := fun r => ⟨rfl, fun i _ => ⟨by simp, by simp, by simp⟩, rfl⟩
  mul := fun x y x' y' h h' => by
    have hxP : x.2 * pallRun W is = pallRun W is * x.2 :=
      (commute_pallRun (fun j hj => (W j).commute_P_of (h.comm j hj).1 (h.comm j hj).2.1)).eq
    refine ⟨h'.recs, fun i hi => ?_, ?_⟩
    · obtain ⟨hZ, hA, hB⟩ := h.comm i hi
      obtain ⟨hZ', hA', hB'⟩ := h'.comm i hi
      refine ⟨?_, ?_, ?_⟩
      · show x'.2 * x.2 * (W i).Z = (W i).Z * (x'.2 * x.2)
        rw [mul_assoc, hZ, ← mul_assoc, hZ', mul_assoc]
      · show x'.2 * x.2 * (W i).A = (W i).A * (x'.2 * x.2)
        rw [mul_assoc, hA, ← mul_assoc, hA', mul_assoc]
      · show x'.2 * x.2 * (W i).B = (W i).B * (x'.2 * x.2)
        rw [mul_assoc, hB, ← mul_assoc, hB', mul_assoc]
    · show y'.2 * y.2 * pallRun W is = x'.2 * x.2 * pallRun W is
      calc y'.2 * y.2 * pallRun W is = y'.2 * (y.2 * pallRun W is) := by rw [mul_assoc]
        _ = y'.2 * (x.2 * pallRun W is) := by rw [h.agree]
        _ = y'.2 * (pallRun W is * x.2) := by rw [hxP]
        _ = (y'.2 * pallRun W is) * x.2 := by rw [mul_assoc]
        _ = (x'.2 * pallRun W is) * x.2 := by rw [h'.agree]
        _ = x'.2 * (pallRun W is * x.2) := by rw [mul_assoc]
        _ = x'.2 * (x.2 * pallRun W is) := by rw [hxP]
        _ = x'.2 * x.2 * pallRun W is := by rw [mul_assoc]

/-- The context of trip `i` of a loop. -/
def tripCtx (ctx : Context) (v : String) (lo : GExpr) (i : Nat) : Context :=
  { ctx with env := (v, ctx.index lo + i) :: ctx.env }

/-- The fresh records of a loop of `n = hi - lo` trips: `c[x0]`, `c[x1]`, `c[x2]` of each trip. -/
def slotLoop (ctx : Context) (v : String) (lo hi x0 x1 x2 : GExpr) : CReg → Nat → Prop :=
  fun reg j => reg = .c ∧ ∃ i, i < ctx.index hi - ctx.index lo ∧
    (j = (tripCtx ctx v lo i).index x0 ∨ j = (tripCtx ctx v lo i).index x1 ∨
      j = (tripCtx ctx v lo i).index x2)

theorem kraus_forRange (K : AtomK d) (ctx : Context) (v : String) (lo hi : GExpr)
    (b : QParamPPMAST) (r : Recs) :
    kraus K ctx (.forRange v lo hi b) r
      = krausRun (fun i => kraus K (tripCtx ctx v lo i) b) (List.range (ctx.index hi - ctx.index lo)) r :=
  rfl

end Loops


section LoopTheorem

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem splitAst_win (c h x0 x1 : GExpr) : WinL (splitAst c h x0 x1) :=
  allAtoms_winL _ (by simp [splitAst, AllAtoms])

theorem eraseAst_win (c h x2 : GExpr) : WinL (eraseAst c h x2) :=
  allAtoms_winL _ (by simp [eraseAst, AllAtoms])

/-- The loops of the pass form a protocol for the pairs of their trips. -/
theorem loop_protocol {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j) :
    Protocol K ctx (slotLoop ctx v lo hi x0 x1 x2) FS
      (.forRange v lo hi (splitAst c h x0 x1)) (.forRange v lo hi (eraseAst c h x2))
      (sigmaRun W (List.range (ctx.index hi - ctx.index lo)))
      (epsRun W (List.range (ctx.index hi - ctx.index lo)))
      (resetRun W (List.range (ctx.index hi - ctx.index lo)))
      (KRelN W (List.range (ctx.index hi - ctx.index lo))) := by
  have hslot : ∀ i, i < ctx.index hi - ctx.index lo → ∀ k : Fin 3,
      slotLoop ctx v lo hi x0 x1 x2 .c
        (match k with
          | 0 => (tripCtx ctx v lo i).index x0
          | 1 => (tripCtx ctx v lo i).index x1
          | 2 => (tripCtx ctx v lo i).index x2) := by
    intro i hi' k
    refine ⟨rfl, i, hi', ?_⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have s0 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x0) := fun i h' => hslot i h' 0
  have s1 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x1) := fun i h' => hslot i h' 1
  have s2 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x2) := fun i h' => hslot i h' 2
  have hsum_split : ∀ i ∈ List.range (ctx.index hi - ctx.index lo), ∀ r Z,
      ksum (kraus K (tripCtx ctx v lo i) (splitAst c h x0 x1) r) Z = (W i).sigma Z := by
    intro i hi' r Z
    rw [kraus_split (hP i (List.mem_range.mp hi')) r]
    simp only [ksum, Wires.sigma, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fintype.sum_bool]
    abel
  have hsum_erase : ∀ i ∈ List.range (ctx.index hi - ctx.index lo), ∀ r Z,
      ksum (kraus K (tripCtx ctx v lo i) (eraseAst c h x2) r) Z = (W i).eps Z := by
    intro i hi' r Z
    rw [kraus_erase (hP i (List.mem_range.mp hi')) r]
    simp only [ksum, Wires.eps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fintype.sum_bool]
    abel
  exact
  { spl_win := by
      show WinL (splitAst c h x0 x1)
      exact splitAst_win c h x0 x1
    ers_win := by
      show WinL (eraseAst c h x2)
      exact eraseAst_win c h x2
    spl_sum := fun r Y => krausRun_sum _ hsum_split r Y
    spl_same := by
      intro r
      refine krausRun_same _ ?_ r
      intro i hi' r' q hq
      have hi'' := List.mem_range.mp hi'
      have hq' : q ∈ kraus K (tripCtx ctx v lo i) (splitAst c h x0 x1) r' := hq
      rw [kraus_split (hP i hi'') r'] at hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl <;>
        exact same_trans (same_write _ r' .c _ _ (s0 i hi''))
          (same_write _ _ .c _ _ (s1 i hi''))
    ers_osum := by
      intro r2 Y rec
      refine osum_krausRun _ ?_ ?_ hsum_erase r2 Y rec
      · intro i hi' r Z rec'
        exact osum_erase (hP i (List.mem_range.mp hi')) (hFS _ _ (s2 i (List.mem_range.mp hi'))) r Z rec'
      · intro i hi' r q hq rec'
        have hi'' := List.mem_range.mp hi'
        have hq' : q ∈ kraus K (tripCtx ctx v lo i) (eraseAst c h x2) r := hq
        rw [kraus_erase (hP i hi'') r] at hq'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl <;>
          exact same_write_iff (hFS _ _ (s2 i hi'')) r _ rec'
    ε_add := epsRun_add _
    R_add := resetRun_add _
    R_zero := resetRun_zero _
    rel := KRelN.relOK _
    core := fun x y hxy ρ => coreN hF x.2 y.2 ρ hxy.comm hxy.agree }

/-- **`stream_sound_loop`.**  The pass's call window with `n` cold wires: the loop of `n` splits,
the rewritten middle `U'` (the call with the scratch arguments), the loop of `n` erases.  The
pairs `(c_z, h_z)` are independent (distinct wires: `Family`).  The middle is related to the
original `U` by the contract `KRelN`: its Kraus operators commute with every pair, and the rewritten
one agrees with them on the intersection of the supports `Z_c Z_h = +1`; `U'` neither reads nor
writes the fresh records.  Then, with those records traced out, the composite is `U` followed by the
`n` resets. -/
theorem stream_sound_loop {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    {U U' : QParamPPMAST}
    (hrew : RewritesR (KRelN W (List.range (ctx.index hi - ctx.index lo))) K ctx ctx U U')
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j)
    (hobl : Obl (slotLoop ctx v lo hi x0 x1 x2) K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (.forRange v lo hi (splitAst c h x0 x1))
          (.app U' (.forRange v lo hi (eraseAst c h x2)))) s) rec
      = resetRun W (List.range (ctx.index hi - ctx.index lo))
          (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) :=
  stream_sound_abs (loop_protocol hP hF hFS) hFS hrew hobl s rec

/-- **`stream_sound_call_loop`.**  A gadget call `g(args) @ m`, taken through its contract against
the `n` pairs (it reads the `n` cold wires only as `Z`, so its Kraus operators commute with every
pair; the emitted call `g(args') @ m'` agrees with it where the `n` cold wires equal their scratch
copies), is streamed through the `n` scratch wires by the loops of the pass. -/
theorem stream_sound_call_loop {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    (name : String) (args args' : List GExpr) (m m' : MapExpr)
    (hspec : ∀ r, List.Forall₂ (KRelN W (List.range (ctx.index hi - ctx.index lo)))
      (K ctx (.call name args m) r) (K ctx (.call name args' m') r))
    (hobl : Oblivious (slotLoop ctx v lo hi x0 x1 x2) (K ctx (.call name args' m')))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (.forRange v lo hi (splitAst c h x0 x1))
          (.app (.call name args' m') (.forRange v lo hi (eraseAst c h x2)))) s) rec
      = resetRun W (List.range (ctx.index hi - ctx.index lo))
          (obs FS (evalBody (krausAlg K) (krausCall K) ctx (.call name args m) s) rec) :=
  stream_sound_loop hP hF
    (RewritesR.atom (p := QParamPPMAST.call name args m) (p' := QParamPPMAST.call name args' m')
      trivial trivial hspec)
    hFS (Obl.atom (p := QParamPPMAST.call name args' m') trivial hobl) s rec

end LoopTheorem


/-! ## §6. The hypotheses are satisfiable

Two qubits, `c` and `h`: `Z_c = Z ⊗ I`, `Z_h = I ⊗ Z`, `X_h = I ⊗ X` on `Bool × Bool`, as explicit
matrices.  `exampleWires` is a `Wires` (the operators of the scratch pair satisfy every relation
`stream_sound` uses), so the theorems are not about an empty class of models. -/

section Example

/-- `Z_c`: the sign of the first bit. -/
noncomputable def exZ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 then -1 else 1

/-- `Z_h`: the sign of the second bit. -/
noncomputable def exA : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.2 then -1 else 1

/-- `X_h`: flips the second bit. -/
noncomputable def exB : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0

theorem example_relations :
    exZᴴ = exZ ∧ exAᴴ = exA ∧ exBᴴ = exB ∧ exZ * exZ = 1 ∧ exA * exA = 1 ∧ exB * exB = 1 ∧
    exZ * exA = exA * exZ ∧ exZ * exB = exB * exZ ∧ exA * exB = -(exB * exA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨a, b⟩ ⟨a', b'⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [exZ, exA, exB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]

/-- A concrete pair of scratch operators. -/
noncomputable def exampleWires : Wires (Bool × Bool) where
  Z := exZ
  A := exA
  B := exB
  herm_Z := example_relations.1
  herm_A := example_relations.2.1
  herm_B := example_relations.2.2.1
  sq_Z := example_relations.2.2.2.1
  sq_A := example_relations.2.2.2.2.1
  sq_B := example_relations.2.2.2.2.2.1
  comm_ZA := example_relations.2.2.2.2.2.2.1
  comm_ZB := example_relations.2.2.2.2.2.2.2.1
  anti_AB := example_relations.2.2.2.2.2.2.2.2

end Example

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
#verify_clean kraus_rel
open FormalRV.Compile.Passes.StreamZ in
#verify_clean kraus_oblivious
open FormalRV.Compile.Passes.StreamZ in
#verify_clean krausAlg_measP
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_core
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_call
open FormalRV.Compile.Passes.StreamZ in
#verify_clean coreN
open FormalRV.Compile.Passes.StreamZ in
#verify_clean evalBody_krausL
open FormalRV.Compile.Passes.StreamZ in
#verify_clean kraus_relR
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_abs
open FormalRV.Compile.Passes.StreamZ in
#verify_clean loop_protocol
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_loop
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_call_loop
open FormalRV.Compile.Passes.StreamZ in
#verify_clean example_relations
