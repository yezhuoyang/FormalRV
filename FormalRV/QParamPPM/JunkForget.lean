import FormalRV.QParamPPM.HLoopEncapsulation
import FormalRV.QParamSpec.QParam.QParamMeaning

/-!
# The `H`-loop junk is invisible to `forgetRest`

This module proves that `forgetRest` over a spec's rest wires absorbs the junk of a compiled `H`
loop (`forgetRest_hLoopJunk`), so the Σ-arm of the compiled program is the Σ-arm of the source.

The Σ-arm of a spec (`satisfiesKetStab`) compares two states only after `forgetRest` over the
rest wires `rs` — every wire the `ensures` does not name.  The PPM lowering of an `H` loop
(`hLoop_lowers`) equals the source channel up to the junk
`junkFoldL (hCellJ dim A R) (List.range n) id`, which acts only on the loop's private wires
(rotation ancillas `A i j`, records `R i m`) — all of which lie in `rs`.

No reasoning is done about `2^k` branches.  Every fact is local to one leaf and composed:

| step | what it says |
|---|---|
| `resetAt_conjBy_pad_clean` | a reset on `A` turns `conjBy (pad A N)` of an `A`-clean state into a scalar |
| `forgetRest_conjBy_pad_clean` | the same through a whole `forgetRest` containing `A` |
| `forgetRest_conjBy_padX_mem` | `forgetRest` is blind to an `X` on any of its wires |
| `junkWeight_sum` | the two Kraus weights of the `X_A`-measurement of `|Y+⟩` sum to `1` |
| `forgetRest_qrJunk` | one quarter-rotation's junk is absorbed |
| `forgetRest_hCellJ` | the `H` cell's three junks are absorbed |
| `forgetRest_junkFoldL` | the generic fold |
| `forgetRest_hLoopJunk` | the loop's junk is absorbed, from `LoopWires` |
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.JunkForget

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.HLoopEncapsulation
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-! ## §0 `forgetRest` is linear (it is a `c_eval`) -/

/-- `forgetRest` is homogeneous.  Restates `FormalRV.QParamSpec.BasisForget.forgetRest_smul`
(`Basis/ForgetMix.lean:49-51`), whose file is not in this import closure. -/
theorem forgetRest_smul (dim : Nat) (rs : List Nat) (k : ℂ) (ρ : DensityMat dim) :
    forgetRest dim rs (k • ρ) = k • forgetRest dim rs ρ :=
  c_eval_smul _ _ _

/-- `forgetRest` is additive.  Restates `FormalRV.QParamSpec.BasisForget.forgetRest_add`
(`Basis/ForgetMix.lean:53-55`), whose file is not in this import closure. -/
theorem forgetRest_add (dim : Nat) (rs : List Nat) (ρ σ : DensityMat dim) :
    forgetRest dim rs (ρ + σ) = forgetRest dim rs ρ + forgetRest dim rs σ :=
  c_eval_add _ _ _

/-! ## §1 A reset on one wire vs. a padded operator on another / the same wire -/

/-- A reset on `w` commutes with `conjBy (pad_u A N)` when `w ≠ A` — no bounds needed. -/
theorem resetAt_comm_conjBy_pad (dim w A : Nat) (hwA : w ≠ A) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : DensityMat dim) :
    c_eval (resetAt dim w) (conjBy (pad_u dim A N) σ)
      = conjBy (pad_u dim A N) (c_eval (resetAt dim w) σ) := by
  have hc : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (τ : DensityMat dim),
      conjBy (pad_u dim w M) (conjBy (pad_u dim A N) τ)
        = conjBy (pad_u dim A N) (conjBy (pad_u dim w M) τ) :=
    fun M τ => conjBy_comm_of (pad_u_disjoint_comm' dim w A M N hwA) τ
  unfold resetAt
  rw [c_eval_meas_X_conj, c_eval_meas_X_conj, proj_true_eq_pad, proj_false_eq_pad, conjBy_add]
  simp only [hc]

/-- A reset on `w ≠ A` keeps `A` clean — no bounds needed. -/
theorem suppAt_resetAt_other (dim w A : Nat) (hwA : w ≠ A) (σ : DensityMat dim)
    (hσ : SuppAt dim A false σ) : SuppAt dim A false (c_eval (resetAt dim w) σ) := by
  unfold resetAt
  rw [c_eval_meas_X_conj, proj_true_eq_pad, proj_false_eq_pad]
  exact suppAt_add
    (suppAt_conjBy _ (pad_comm_proj dim w A hwA σx false)
      (suppAt_conjBy _ (pad_comm_proj dim w A hwA proj1 false) hσ))
    (suppAt_conjBy _ (pad_comm_proj dim w A hwA proj0 false) hσ)

/-- A reset on a clean wire does nothing. -/
theorem resetAt_clean (dim A : Nat) (σ : DensityMat dim) (hσ : SuppAt dim A false σ) :
    c_eval (resetAt dim A) σ = σ := by
  unfold resetAt
  rw [c_eval_meas_X_conj, suppAt_conjBy_kill_ft hσ, conjBy_zero, zero_add, suppAt_conjBy_eq hσ]

/-- `|N₀₀|² + |N₁₀|²` — the weight a reset on `A` leaves behind after `conjBy (pad A N)` of an
`A`-clean state. -/
noncomputable def junkWeight (N : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  star (N 0 0) * N 0 0 + star (N 1 0) * N 1 0

theorem σx_proj1_N_proj0 (N : Matrix (Fin 2) (Fin 2) ℂ) :
    σx * (proj1 * N * proj0) = N 1 0 • proj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    simp [σx, proj0, proj1]

theorem proj0_N_proj0 (N : Matrix (Fin 2) (Fin 2) ℂ) :
    proj0 * N * proj0 = N 0 0 • proj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    simp [proj0]

/-- **(R)** A reset on `A` after `conjBy (pad A N)` of an `A`-clean state is the scalar
`junkWeight N` times the state. -/
theorem resetAt_conjBy_pad_clean (dim A : Nat) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : DensityMat dim) (hσ : SuppAt dim A false σ) :
    c_eval (resetAt dim A) (conjBy (pad_u dim A N) σ) = junkWeight N • σ := by
  have hclean : conjBy (BaseUCom.proj A dim false) σ = σ := suppAt_conjBy_eq hσ
  rw [proj_false_eq_pad] at hclean
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      conjBy (pad_u dim A M) (conjBy (pad_u dim A N) σ)
        = conjBy (pad_u dim A (M * N * proj0)) σ := by
    intro M
    conv_lhs => rw [← hclean]
    rw [← conjBy_mul, ← conjBy_mul, pad_u_mul_pad_u, pad_u_mul_pad_u]
  unfold resetAt
  rw [c_eval_meas_X_conj, proj_true_eq_pad, proj_false_eq_pad, key, key, ← conjBy_mul,
      pad_u_mul_pad_u, σx_proj1_N_proj0, proj0_N_proj0, pad_u_smul, pad_u_smul, conjBy_smul,
      conjBy_smul, hclean, ← add_smul]
  congr 1
  unfold junkWeight
  ring

/-- **(F)** `forgetRest` over a list containing `A` turns `conjBy (pad A N)` of an `A`-clean
state into `junkWeight N` times the forgotten state. -/
theorem forgetRest_conjBy_pad_clean (dim A : Nat) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (rs : List Nat), A ∈ rs → ∀ (σ : DensityMat dim), SuppAt dim A false σ →
      forgetRest dim rs (conjBy (pad_u dim A N) σ) = junkWeight N • forgetRest dim rs σ
  | [], hA, _, _ => absurd hA (by simp)
  | w :: t, hA, σ, hσ => by
      by_cases hwA : w = A
      · subst hwA
        rw [forgetRest_cons, forgetRest_cons, resetAt_conjBy_pad_clean dim w N σ hσ,
            resetAt_clean dim w σ hσ, forgetRest_smul]
      · have hmem : A ∈ t := by
          rcases List.mem_cons.mp hA with h | h
          · exact absurd h.symm hwA
          · exact h
        rw [forgetRest_cons, forgetRest_cons, resetAt_comm_conjBy_pad dim w A hwA]
        exact forgetRest_conjBy_pad_clean dim A N t hmem _ (suppAt_resetAt_other dim w A hwA σ hσ)

/-! ## §2 `forgetRest` is blind to an `X` on any of its wires -/

/-- A reset on `w` does not see an `X` on `w`. -/
theorem resetAt_conjBy_padX (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (conjBy (pad_u dim w σx) ρ) = c_eval (resetAt dim w) ρ := by
  unfold resetAt
  rw [c_eval_meas_X_conj, c_eval_meas_X_conj, proj_true_eq_pad, proj_false_eq_pad]
  simp only [← conjBy_mul, pad_u_mul_pad_u]
  rw [← Matrix.mul_assoc, σx_proj1_σx, σx_mul_proj1, add_comm]

/-- **(X)** `forgetRest` over a list containing `w` is blind to `conjBy (pad w σx)`. -/
theorem forgetRest_conjBy_padX_mem (dim w : Nat) :
    ∀ (rs : List Nat), w ∈ rs → ∀ (ρ : DensityMat dim),
      forgetRest dim rs (conjBy (pad_u dim w σx) ρ) = forgetRest dim rs ρ
  | [], hw, _ => absurd hw (by simp)
  | v :: t, hw, ρ => by
      by_cases hvw : v = w
      · subst hvw
        rw [forgetRest_cons, forgetRest_cons, resetAt_conjBy_padX]
      · have hmem : w ∈ t := by
          rcases List.mem_cons.mp hw with h | h
          · exact absurd h.symm hvw
          · exact h
        rw [forgetRest_cons, forgetRest_cons, resetAt_comm_conjBy_pad dim v w hvw,
            forgetRest_conjBy_padX_mem dim w t hmem]

/-! ## §3 One quarter-rotation's junk -/

/-- **(M)** `mzInto A rr` on a state clean on both `A` and `rr` is the identity. -/
theorem mzInto_on_clean (dim A rr : Nat) (τ : DensityMat dim) (hA : SuppAt dim A false τ)
    (hrr : SuppAt dim rr false τ) : c_eval (mzIntoComC dim A rr) τ = τ := by
  unfold mzIntoComC
  rw [c_eval_useq_rw, c_eval_meas_X_conj A rr, suppAt_conjBy_kill_ft hA, conjBy_zero, zero_add,
      suppAt_conjBy_eq hA, c_eval_meas_X_conj rr A, suppAt_conjBy_kill_ft hrr, conjBy_zero,
      zero_add, suppAt_conjBy_eq hrr]

/-- `H · P_b · H` as a 2×2 matrix — the `X`-basis projector. -/
noncomputable def hProj (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  hMatrix * (BaseUCom.bool_to_matrix b * hMatrix)

/-- **(P)** `projX dim A b` is a padded 2×2 matrix. -/
theorem projX_eq_pad (dim A : Nat) (hA : A < dim) (b : Bool) :
    projX dim A b = pad_u dim A (hMatrix * (BaseUCom.bool_to_matrix b * hMatrix)) := by
  rw [← padH_proj_padH dim A hA b]
  show pad_u dim A hMatrix * (pad_u dim A (BaseUCom.bool_to_matrix b) * pad_u dim A hMatrix) = _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]

/-- The Kraus operator of outcome `b` of the `X_A` measurement of `|Y+⟩`, on the clean ancilla. -/
noncomputable def qrKraus (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  hProj b * prepY

theorem junkWeight_eq_entry (N : Matrix (Fin 2) (Fin 2) ℂ) : junkWeight N = (Nᴴ * N) 0 0 := by
  simp [junkWeight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem proj1_conjTranspose : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj1]

theorem bool_to_matrix_mul_self (b : Bool) :
    BaseUCom.bool_to_matrix b * BaseUCom.bool_to_matrix b = BaseUCom.bool_to_matrix b := by
  cases b
  · exact proj0_mul_proj0
  · exact proj1_mul_proj1

theorem hProj_conjTranspose (b : Bool) : (hProj b)ᴴ = hProj b := by
  unfold hProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMatrix_conjTranspose,
      BaseUCom.bool_to_matrix_conjTranspose, Matrix.mul_assoc]

theorem hProj_mul_hProj (b : Bool) : hProj b * hProj b = hProj b := by
  unfold hProj
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hMatrix hMatrix, hMatrix_mul_hMatrix, σi_eq_one, Matrix.one_mul,
      ← Matrix.mul_assoc (BaseUCom.bool_to_matrix b), bool_to_matrix_mul_self]

theorem hProj_true_add_false : hProj true + hProj false = 1 := by
  unfold hProj
  rw [← Matrix.mul_add, ← Matrix.add_mul, BaseUCom.bool_to_matrix_true,
      BaseUCom.bool_to_matrix_false, add_comm, proj0_add_proj1_eq_id, σi_eq_one, Matrix.one_mul,
      hMatrix_mul_hMatrix, σi_eq_one]

theorem sdgMatrix_mul_sMatrix : sdgMatrix * sMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sdgMatrix, sMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem prepY_conjTranspose_mul_prepY : prepYᴴ * prepY = proj0 := by
  unfold prepY
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMatrix_conjTranspose,
      sMatrix_conjTranspose, proj0_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc sdgMatrix sMatrix, sdgMatrix_mul_sMatrix, Matrix.one_mul,
      ← Matrix.mul_assoc hMatrix hMatrix, hMatrix_mul_hMatrix, σi_eq_one, Matrix.one_mul,
      proj0_mul_proj0]

theorem qrKraus_conjTranspose_mul (b : Bool) :
    (qrKraus b)ᴴ * qrKraus b = prepYᴴ * (hProj b * prepY) := by
  unfold qrKraus
  rw [Matrix.conjTranspose_mul, hProj_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hProj b) (hProj b), hProj_mul_hProj]

/-- **(W)** The two Kraus weights sum to one. -/
theorem junkWeight_sum : junkWeight (qrKraus true) + junkWeight (qrKraus false) = 1 := by
  rw [junkWeight_eq_entry, junkWeight_eq_entry, ← Matrix.add_apply, qrKraus_conjTranspose_mul,
      qrKraus_conjTranspose_mul, ← Matrix.mul_add, ← Matrix.add_mul, hProj_true_add_false,
      Matrix.one_mul, prepY_conjTranspose_mul_prepY]
  simp [proj0]

/-- The junk command's channel on a clean ancilla: two Kraus terms, the first flagged in `r1`. -/
theorem c_eval_qrJunkCom_clean (dim A rr r1 : Nat) (hA : A < dim) (hr1A : r1 ≠ A)
    (τ : DensityMat dim) (hτA : SuppAt dim A false τ) (hτrr : SuppAt dim rr false τ) :
    c_eval (qrJunkCom dim A rr r1) τ
      = conjBy (pad_u dim r1 σx) (conjBy (pad_u dim A (qrKraus true)) τ)
        + conjBy (pad_u dim A (qrKraus false)) τ := by
  have hK : ∀ b, conjBy (projX dim A b) (conjBy (pad_u dim A prepY) τ)
      = conjBy (pad_u dim A (qrKraus b)) τ := by
    intro b
    rw [projX_eq_pad dim A hA, ← conjBy_mul, pad_u_mul_pad_u]
    rfl
  unfold qrJunkCom
  rw [c_eval_useq_rw, c_eval_useq_rw, mzInto_on_clean dim A rr τ hτA hτrr,
      prepY_channel dim A τ hτA, measXrec_channel dim A r1 hA hr1A, hK, hK]

/-- **(Q)** `forgetRest` over a list containing the ancilla and both records absorbs one
quarter-rotation's junk, on a state clean on `A` and `rr`. -/
theorem forgetRest_qrJunk (dim A rr r0 r1 : Nat) (hA : A < dim) (hr1A : r1 ≠ A)
    (rs : List Nat) (hArs : A ∈ rs) (hr0 : r0 ∈ rs) (hr1 : r1 ∈ rs)
    (τ : DensityMat dim) (hτA : SuppAt dim A false τ) (hτrr : SuppAt dim rr false τ) :
    forgetRest dim rs (qrJunk dim A rr r0 r1 τ) = forgetRest dim rs τ := by
  show forgetRest dim rs (mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) τ)) = _
  rw [mixOn_conjBy, forgetRest_smul, forgetRest_add, forgetRest_conjBy_padX_mem dim r0 rs hr0,
      c_eval_qrJunkCom_clean dim A rr r1 hA hr1A τ hτA hτrr, forgetRest_add,
      forgetRest_conjBy_padX_mem dim r1 rs hr1,
      forgetRest_conjBy_pad_clean dim A (qrKraus true) rs hArs τ hτA,
      forgetRest_conjBy_pad_clean dim A (qrKraus false) rs hArs τ hτA,
      ← add_smul, junkWeight_sum, one_smul, ← two_smul ℂ, smul_smul]
  norm_num

/-! ## §4 The `H` cell's three junks -/

/-- **(C)** `forgetRest` over a list containing trip `i`'s private wires absorbs the cell's junk,
on a state clean on those wires. -/
theorem forgetRest_hCellJ (dim : Nat) (A R : Nat → Nat → Nat) (i : Nat) (rs : List Nat)
    (hlt : ∀ w ∈ hCellPriv A R i, w < dim) (hnd : (hCellPriv A R i).Nodup)
    (hrs : ∀ w ∈ hCellPriv A R i, w ∈ rs)
    (τ : DensityMat dim) (hτ : CleanOn dim (hCellPriv A R i) τ) :
    forgetRest dim rs (hCellJ dim A R i τ) = forgetRest dim rs τ := by
  simp only [hCellPriv, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
             List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h0a, h0b⟩,
          ⟨h12, h13, h14, h15, h16, h17, h18, h19, h1a, h1b⟩,
          ⟨h23, h24, h25, h26, h27, h28, h29, h2a, h2b⟩,
          ⟨h34, h35, h36, h37, h38, h39, h3a, h3b⟩,
          ⟨h45, h46, h47, h48, h49, h4a, h4b⟩,
          ⟨h56, h57, h58, h59, h5a, h5b⟩,
          ⟨h67, h68, h69, h6a, h6b⟩,
          ⟨h78, h79, h7a, h7b⟩,
          ⟨h89, h8a, h8b⟩,
          ⟨h9a, h9b⟩,
          hab⟩ := hnd
  have hin : ∀ w ∈ hCellPriv A R i, w ∈ rs := hrs
  have hd : ∀ w ∈ hCellPriv A R i, w < dim := hlt
  have hc : ∀ w ∈ hCellPriv A R i, SuppAt dim w false τ := hτ
  -- cleanliness of the later wires after the earlier junks
  have h1 : CleanOn dim [A i 1, R i 3, A i 2, R i 6] (qrJunk dim (A i 0) (R i 0) (R i 1) (R i 2) τ) := by
    refine qrJunk_keeps_clean (hd _ (by simp [hCellPriv])) ?_ τ ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34⟩
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h05, Ne.symm h15, Ne.symm h25, Ne.symm h35⟩
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h08, Ne.symm h18, Ne.symm h28, Ne.symm h38⟩
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h09, Ne.symm h19, Ne.symm h29, Ne.symm h39⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact hc _ (by simp [hCellPriv])
  have h2 : CleanOn dim [A i 2, R i 6]
      (qrJunk dim (A i 1) (R i 3) (R i 4) (R i 5)
        (qrJunk dim (A i 0) (R i 0) (R i 1) (R i 2) τ)) := by
    refine qrJunk_keeps_clean (hd _ (by simp [hCellPriv])) ?_ _ ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h48, Ne.symm h58, Ne.symm h68, Ne.symm h78⟩
      · exact ⟨hd _ (by simp [hCellPriv]), Ne.symm h49, Ne.symm h59, Ne.symm h69, Ne.symm h79⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h1 _ (by simp)
      · exact h1 _ (by simp)
  show forgetRest dim rs
      (qrJunk dim (A i 2) (R i 6) (R i 7) (R i 8)
        (qrJunk dim (A i 1) (R i 3) (R i 4) (R i 5)
          (qrJunk dim (A i 0) (R i 0) (R i 1) (R i 2) τ))) = _
  rw [forgetRest_qrJunk dim (A i 2) (R i 6) (R i 7) (R i 8) (hd _ (by simp [hCellPriv]))
        (Ne.symm h8b) rs (hin _ (by simp [hCellPriv])) (hin _ (by simp [hCellPriv]))
        (hin _ (by simp [hCellPriv])) _ (h2 _ (by simp)) (h2 _ (by simp)),
      forgetRest_qrJunk dim (A i 1) (R i 3) (R i 4) (R i 5) (hd _ (by simp [hCellPriv]))
        (Ne.symm h47) rs (hin _ (by simp [hCellPriv])) (hin _ (by simp [hCellPriv]))
        (hin _ (by simp [hCellPriv])) _ (h1 _ (by simp)) (h1 _ (by simp)),
      forgetRest_qrJunk dim (A i 0) (R i 0) (R i 1) (R i 2) (hd _ (by simp [hCellPriv]))
        (Ne.symm h03) rs (hin _ (by simp [hCellPriv])) (hin _ (by simp [hCellPriv]))
        (hin _ (by simp [hCellPriv])) _ (hc _ (by simp [hCellPriv])) (hc _ (by simp [hCellPriv]))]

/-! ## §5 The generic fold -/

/-- **(G)** A fold of junks, each absorbed by `forgetRest` on inputs clean on its own wires and
each keeping every OTHER step's wires clean, is absorbed as a whole. -/
theorem forgetRest_junkFoldL (dim : Nat) (rs : List Nat)
    (Jf : Nat → DensityMat dim → DensityMat dim) (Wf : Nat → List Nat) :
    ∀ (l : List Nat) (J0 : DensityMat dim → DensityMat dim) (σ : DensityMat dim),
      (∀ k ∈ l, ∀ τ, CleanOn dim (Wf k) τ → forgetRest dim rs (Jf k τ) = forgetRest dim rs τ) →
      (∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ τ, CleanOn dim (Wf j) τ → CleanOn dim (Wf j) (Jf k τ)) →
      l.Nodup →
      (∀ k ∈ l, CleanOn dim (Wf k) (J0 σ)) →
      forgetRest dim rs (junkFoldL Jf l J0 σ) = forgetRest dim rs (J0 σ)
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, J0, σ, h1, h2, hnd, h4 => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hk, hks⟩ := hnd
      have hkl : k ∈ k :: ks := by simp
      show forgetRest dim rs (junkFoldL Jf ks (Jf k ∘ J0) σ) = _
      rw [forgetRest_junkFoldL dim rs Jf Wf ks (Jf k ∘ J0) σ
            (fun k' hk' => h1 k' (List.mem_cons_of_mem _ hk'))
            (fun k' hk' j hj => h2 k' (List.mem_cons_of_mem _ hk') j (List.mem_cons_of_mem _ hj))
            hks
            (fun k' hk' => h2 k hkl k' (List.mem_cons_of_mem _ hk')
              (fun h => hk (h ▸ hk')) (J0 σ) (h4 k' (List.mem_cons_of_mem _ hk')))]
      exact h1 k hkl (J0 σ) (h4 k hkl)

/-! ## §6 The loop -/

/-- Trip `k`'s junk keeps a DIFFERENT trip `j`'s private wires clean. -/
theorem hCellJ_keeps_priv_clean {dim n : Nat} {Q : Nat → Nat} {M : Nat} {A R : Nat → Nat → Nat}
    (H : LoopWires dim n Q M A R) {k j : Nat} (hk : k < n) (hj : j < n) (hjk : j ≠ k)
    (τ : DensityMat dim) (hτ : CleanOn dim (hCellPriv A R j) τ) :
    CleanOn dim (hCellPriv A R j) (hCellJ dim A R k τ) := by
  have hr : ∀ m, R k m ∈ hCellPriv A R k → R k m < dim := fun m hm =>
    H.lt k hk (R k m) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hsep : ∀ w ∈ hCellPriv A R j, w < dim ∧ ∀ v ∈ hCellPriv A R k, w ≠ v := by
    intro w hw
    refine ⟨H.lt j hj w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)), ?_⟩
    intro v hv
    exact H.disj j hj k hk hjk w (List.mem_cons_of_mem _ hw) v (List.mem_cons_of_mem _ hv)
  unfold hCellJ hCellJunk
  simp only [Function.comp]
  refine qrJunk_keeps_clean (hr 7 (by simp [hCellPriv])) ?_ _
    (qrJunk_keeps_clean (hr 4 (by simp [hCellPriv])) ?_ _
      (qrJunk_keeps_clean (hr 1 (by simp [hCellPriv])) ?_ _ hτ))
  all_goals
    intro w hw
    obtain ⟨hwd, hwp⟩ := hsep w hw
    exact ⟨hwd, hwp _ (by simp [hCellPriv]), hwp _ (by simp [hCellPriv]),
      hwp _ (by simp [hCellPriv]), hwp _ (by simp [hCellPriv])⟩

/-- **(L)** **THE LOOP'S JUNK IS INVISIBLE TO `forgetRest`** over any list containing every
trip's private wires, on a state clean on those wires. -/
theorem forgetRest_hLoopJunk (dim n : Nat) (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat)
    (H : LoopWires dim n Q M A R) (rs : List Nat)
    (hrs : ∀ i < n, ∀ w ∈ hCellPriv A R i, w ∈ rs)
    (σ : DensityMat dim) (hσ : ∀ i < n, CleanOn dim (hCellPriv A R i) σ) :
    forgetRest dim rs (junkFoldL (hCellJ dim A R) (List.range n) id σ) = forgetRest dim rs σ := by
  refine forgetRest_junkFoldL dim rs (hCellJ dim A R) (hCellPriv A R) (List.range n) id σ
    ?_ ?_ List.nodup_range ?_
  · intro k hk τ hτ
    rw [List.mem_range] at hk
    exact forgetRest_hCellJ dim A R k rs
      (fun w hw => H.lt k hk w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      ((H.nd k hk).of_cons.of_cons) (hrs k hk) τ hτ
  · intro k hk j hj hjk τ hτ
    rw [List.mem_range] at hk hj
    exact hCellJ_keeps_priv_clean H hk hj hjk τ hτ
  · intro k hk
    rw [List.mem_range] at hk
    exact hσ k hk

end FormalRV.QParamPPM.JunkForget
