import FormalRV.QParamSpecPPM.Semantics.Approximation
import FormalRV.QParam.ExB_HPhase
import FormalRV.Descent.LadderProd

/-!
# A concrete approximation: truncate the primer's Rz ladder

The implementation is the identity channel. The source is the existing `ExB.rzChainCom`,
with its actual `Rz` matrix semantics. The bound is proved for every input matrix, angle,
and repetition count. No final-error or contraction hypothesis is supplied by the caller.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.RzDropApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParam.ExB Matrix
open scoped Matrix.Norms.L2Operator

/-- The actual one-qubit Rz command has the diagonal used by `Descent.ApproxError`. -/
theorem rz_matrix (θ : ℝ) :
    uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1) =
      Matrix.diagonal ![1, Complex.exp ((θ : ℂ) * Complex.I)] := by
  rw [uc_eval_Rz_eq_pad, pad_u_dim_eq_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.diagonal]

/-- This source gate's norm bound is proved from its actual matrix. -/
theorem rz_norm_le_one (θ : ℝ) : ‖uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1)‖ ≤ 1 := by
  rw [rz_matrix, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  fin_cases i <;> simp [Complex.norm_exp]

/-- The repository's scalar-to-matrix rotation estimate applies to the actual Rz command. -/
theorem rz_drop_matrix_error (θ : ℝ) :
    ‖uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1) - 1‖ ≤ |θ| :=
  FormalRV.Descent.Approx.rotationMat_sub_one_norm_le θ _ (rz_matrix θ)

/-- Dropping one actual Rz has density-channel error at most `2 |θ|`. -/
theorem dropRz_error (θ : ℝ) (ρ : DensityMat 1) :
    ‖c_eval Com.cskip ρ - c_eval (Com.embedU (BaseUCom.Rz θ 0)) ρ‖ ≤
      (2 * |θ|) * ‖ρ‖ := by
  have hδ : ‖(1 : DensityMat 1) - uc_eval (BaseUCom.Rz θ 0)‖ ≤ |θ| := by
    rw [norm_sub_rev]
    exact rz_drop_matrix_error θ
  have h := norm_conjugation_sub_le (1 : DensityMat 1) (uc_eval (BaseUCom.Rz θ 0)) ρ hδ
  have hn : ‖(1 : DensityMat 1)‖ + ‖uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1)‖ ≤ 2 := by
    simpa only [norm_one, one_add_one_eq_two] using
      add_le_add (le_refl ‖(1 : DensityMat 1)‖) (rz_norm_le_one θ)
  calc
    _ ≤ (|θ| * (‖(1 : DensityMat 1)‖ + ‖uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1)‖)) * ‖ρ‖ := by
      simpa only [c_eval, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
    _ ≤ (|θ| * 2) * ‖ρ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg θ)) (norm_nonneg _)
    _ = (2 * |θ|) * ‖ρ‖ := by rw [mul_comm |θ| 2]

/-- A real local capsule with a nonzero approximation budget and no resource junk. -/
theorem dropRz_capsule (θ : ℝ) :
    ApproxEncapsulatesGateOn [] (Com.cskip : BaseCom 1) (BaseUCom.Rz θ 0) id (2 * |θ|) :=
  fun ρ _ => dropRz_error θ ρ

/-- Rz density evolution is nonamplifying in this norm; this is proved, not assumed. -/
theorem rz_channel_lipschitz (θ : ℝ) (σ τ : DensityMat 1) :
    ‖c_eval (Com.embedU (BaseUCom.Rz θ 0)) σ -
      c_eval (Com.embedU (BaseUCom.Rz θ 0)) τ‖ ≤ ‖σ - τ‖ := by
  let U := uc_eval (BaseUCom.Rz θ 0 : BaseUCom 1)
  have hsplit : U * σ * Uᴴ - U * τ * Uᴴ = U * (σ - τ) * Uᴴ := by noncomm_ring
  change ‖U * σ * Uᴴ - U * τ * Uᴴ‖ ≤ ‖σ - τ‖
  rw [hsplit]
  calc
    _ ≤ (‖U‖ * ‖σ - τ‖) * ‖Uᴴ‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖U‖ * ‖σ - τ‖) * ‖U‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (1 * ‖σ - τ‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (rz_norm_le_one θ) (norm_nonneg _))
        (rz_norm_le_one θ) (norm_nonneg _) (by positivity)
    _ = ‖σ - τ‖ := by simp

/-- The existing source ladder is exactly the fold consumed by the clean-lowering theorem. -/
theorem rzChainCom_eq_fold (dim q : Nat) (θ : Nat → ℝ) (n : Nat) :
    rzChainCom dim q θ n = (List.range n).foldl
      (fun acc k => Com.useq acc (Com.embedU (BaseUCom.Rz (θ k) q))) Com.cskip := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [rzChainCom, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [← ih]

private theorem eval_skip_fold {dim : Nat} (l : List Nat) (A : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (l.foldl (fun acc _ => Com.useq acc Com.cskip) A) ρ = c_eval A ρ := by
  induction l generalizing A with
  | nil => rfl
  | cons k ks ih =>
      simpa only [List.foldl_cons, c_eval_useq, c_eval] using ih (Com.useq A Com.cskip)

private theorem junkFoldL_id {dim : Nat} (l : List Nat)
    (J : DensityMat dim → DensityMat dim) : junkFoldL (fun _ => id) l J = J := by
  induction l generalizing J with
  | nil => rfl
  | cons k ks ih => simpa only [junkFoldL, Function.id_comp] using ih J

/-- Dropping every rotation in the actual source ladder: arbitrary angle and natural length.
The loop proof invokes the existing approximate clean fold with empty resource sets. -/
theorem dropRz_loop (θ : ℝ) (n : Nat) :
    ApproxLowersUpToJunkOn [] (Com.cskip : BaseCom 1)
      (rzChainCom 1 0 (fun _ => θ) n) id ((n : ℝ) * (2 * |θ|)) := by
  have h := approxLowersUpToJunkOn_foldl_additive
    (fun _ => (Com.cskip : BaseCom 1))
    (fun _ => Com.embedU (BaseUCom.Rz θ 0)) (fun _ => id) (fun _ => [])
    (fun _ => 2 * |θ|) (List.range n) List.nodup_range
    (fun _ _ => dropRz_capsule θ) (fun _ _ _ _ => junkCommutesWith_id _)
    (fun _ _ _ _ _ ρ _ _ => cleanOn_nil ρ) (fun _ _ => by positivity)
    (fun _ _ _ _ => le_rfl) (fun _ _ σ τ => rz_channel_lipschitz θ σ τ)
    Com.cskip Com.cskip id [] 0
    (approxLowersUpToJunkOn_of_exact (lowersUpToJunkOn_refl [] Com.cskip))
    (fun _ _ => junkCommutesWith_id _) (fun _ _ ρ _ => cleanOn_nil ρ)
    (fun _ _ => le_rfl)
  intro ρ hρ
  have hresult := h ρ hρ
  rw [eval_skip_fold, junkFoldL_id, ← rzChainCom_eq_fold] at hresult
  simpa using hresult

/-- The primer's signed angle convention, for arbitrary repetition count and exponent. -/
theorem dropRz_exponent_loop (n j : Nat) :
    ApproxLowersUpToJunkOn [] (Com.cskip : BaseCom 1)
      (rzChainCom 1 0 (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n) id
      ((n : ℝ) * (2 * |-(Real.pi / (2 : ℝ) ^ j)|)) :=
  dropRz_loop _ n

/-- The same compiler-angle bound without an absolute value. -/
theorem dropRz_exponent_loop_bound (n j : Nat) :
    ApproxLowersUpToJunkOn [] (Com.cskip : BaseCom 1)
      (rzChainCom 1 0 (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n) id
      ((n : ℝ) * (2 * (Real.pi / (2 : ℝ) ^ j))) := by
  have hp : 0 < Real.pi / (2 : ℝ) ^ j :=
    div_pos Real.pi_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j)
  simpa only [abs_neg, abs_of_pos hp] using dropRz_exponent_loop n j

/-- The normalized plus-state density matrix, so truncation has a visible phase error. -/
noncomputable def plusDensity : DensityMat 1 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- At the compiler's admitted exponent three, truncation changes a physical input state.
The nonzero error budget is therefore not hiding an exact identity transformation. -/
theorem dropRz_three_exponent_not_exact :
    c_eval Com.cskip plusDensity ≠
      c_eval (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ 3)) 0)) plusDensity := by
  intro h
  have h10 := congrArg (fun M : DensityMat 1 => M 1 0) h
  simp only [c_eval, rz_matrix] at h10
  norm_num [plusDensity, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal,
    Matrix.conjTranspose_apply] at h10
  have him := congrArg Complex.im h10
  change (Complex.exp (-(↑Real.pi / 8 * Complex.I))).im = 0 at him
  have hargRe : (-(↑Real.pi / 8 * Complex.I) : ℂ).re = 0 := by simp
  have hargIm : (-(↑Real.pi / 8 * Complex.I) : ℂ).im = -(Real.pi / 8) := by simp
  rw [Complex.exp_im, hargRe, hargIm, Real.exp_zero, one_mul, Real.sin_neg] at him
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < Real.pi / 8 by positivity)
    (show Real.pi / 8 < Real.pi by linarith [Real.pi_pos])
  linarith

/-- The existing basis-action theorem identifies the actual padded Rz matrix at any wire. -/
theorem rz_matrix_at (dim q : Nat) (hq : q < dim) (θ : ℝ) :
    uc_eval (BaseUCom.Rz θ q : BaseUCom dim) = Matrix.diagonal (fun k : Fin (2 ^ dim) =>
      if nat_to_funbool dim k.val q then Complex.exp ((θ : ℂ) * Complex.I) else 1) := by
  apply matrix_eq_of_basis_action
  intro k
  rw [FormalRV.Descent.LadderProd.diagonal_mul_basis_vector,
    basis_vector_eq_f_to_vec_nat dim k.val k.isLt, f_to_vec_Rz_uc_eval dim q hq θ]

/-- The full-register Rz norm bound is independent of the spectator-register dimension. -/
theorem rz_norm_le_one_at (dim q : Nat) (hq : q < dim) (θ : ℝ) :
    ‖uc_eval (BaseUCom.Rz θ q : BaseUCom dim)‖ ≤ 1 := by
  rw [rz_matrix_at dim q hq θ]
  apply FormalRV.Descent.LadderProd.norm_diagonal_le_of_entries _ 1 zero_le_one
  intro k
  split <;> simp [Complex.norm_exp]

/-- The same matrix drop bound on the entire register, proved using its existing diagonal
norm toolkit and chord-to-arc bound. -/
theorem rz_drop_matrix_error_at (dim q : Nat) (hq : q < dim) (θ : ℝ) :
    ‖uc_eval (BaseUCom.Rz θ q : BaseUCom dim) - 1‖ ≤ |θ| := by
  rw [rz_matrix_at dim q hq θ]
  apply FormalRV.Descent.LadderProd.norm_diagonal_sub_one_le _ _ (abs_nonneg θ)
  intro k
  split
  · exact FormalRV.Framework.ApproxQFT.dropRotationError_le θ
  · simp

/-- Full-register density error: spectators may be entangled with the rotated data qubit. -/
theorem dropRz_error_at (dim q : Nat) (hq : q < dim) (θ : ℝ) (ρ : DensityMat dim) :
    ‖c_eval Com.cskip ρ - c_eval (Com.embedU (BaseUCom.Rz θ q)) ρ‖ ≤
      (2 * |θ|) * ‖ρ‖ := by
  let U : DensityMat dim := uc_eval (BaseUCom.Rz θ q)
  have hδ : ‖(1 : DensityMat dim) - U‖ ≤ |θ| := by
    rw [norm_sub_rev]
    exact rz_drop_matrix_error_at dim q hq θ
  have h := norm_conjugation_sub_le (1 : DensityMat dim) U ρ hδ
  have hn : ‖(1 : DensityMat dim)‖ + ‖U‖ ≤ 2 := by
    simpa only [one_add_one_eq_two] using add_le_add
      FormalRV.Descent.LadderProd.norm_one_le_one (rz_norm_le_one_at dim q hq θ)
  calc
    _ ≤ (|θ| * (‖(1 : DensityMat dim)‖ + ‖U‖)) * ‖ρ‖ := by
      simpa only [c_eval, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
    _ ≤ (|θ| * 2) * ‖ρ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg θ)) (norm_nonneg _)
    _ = (2 * |θ|) * ‖ρ‖ := by rw [mul_comm |θ| 2]

/-- An actual local capsule for every valid data-wire address and arbitrary register width. -/
theorem dropRz_capsule_at (dim q : Nat) (hq : q < dim) (θ : ℝ) :
    ApproxEncapsulatesGateOn [] (Com.cskip : BaseCom dim) (BaseUCom.Rz θ q) id (2 * |θ|) :=
  fun ρ _ => dropRz_error_at dim q hq θ ρ

/-- The full-register Rz density channel does not amplify the chosen norm. -/
theorem rz_channel_lipschitz_at (dim q : Nat) (hq : q < dim) (θ : ℝ)
    (σ τ : DensityMat dim) :
    ‖c_eval (Com.embedU (BaseUCom.Rz θ q)) σ -
      c_eval (Com.embedU (BaseUCom.Rz θ q)) τ‖ ≤ ‖σ - τ‖ := by
  let U := uc_eval (BaseUCom.Rz θ q : BaseUCom dim)
  have hsplit : U * σ * Uᴴ - U * τ * Uᴴ = U * (σ - τ) * Uᴴ := by noncomm_ring
  change ‖U * σ * Uᴴ - U * τ * Uᴴ‖ ≤ ‖σ - τ‖
  rw [hsplit]
  calc
    _ ≤ (‖U‖ * ‖σ - τ‖) * ‖Uᴴ‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖U‖ * ‖σ - τ‖) * ‖U‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (1 * ‖σ - τ‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (rz_norm_le_one_at dim q hq θ) (norm_nonneg _))
        (rz_norm_le_one_at dim q hq θ) (norm_nonneg _) (by positivity)
    _ = ‖σ - τ‖ := by simp

/-- Arbitrary register size, valid data-wire address, angle, and repetition count; the
source remains the existing `rzChainCom`, and the proof uses the existing clean fold. -/
theorem dropRz_loop_at (dim q : Nat) (hq : q < dim) (θ : ℝ) (n : Nat) :
    ApproxLowersUpToJunkOn [] (Com.cskip : BaseCom dim)
      (rzChainCom dim q (fun _ => θ) n) id ((n : ℝ) * (2 * |θ|)) := by
  have h := approxLowersUpToJunkOn_foldl_additive
    (fun _ => (Com.cskip : BaseCom dim))
    (fun _ => Com.embedU (BaseUCom.Rz θ q)) (fun _ => id) (fun _ => [])
    (fun _ => 2 * |θ|) (List.range n) List.nodup_range
    (fun _ _ => dropRz_capsule_at dim q hq θ) (fun _ _ _ _ => junkCommutesWith_id _)
    (fun _ _ _ _ _ ρ _ _ => cleanOn_nil ρ) (fun _ _ => by positivity)
    (fun _ _ _ _ => le_rfl) (fun _ _ σ τ => rz_channel_lipschitz_at dim q hq θ σ τ)
    Com.cskip Com.cskip id [] 0
    (approxLowersUpToJunkOn_of_exact (lowersUpToJunkOn_refl [] Com.cskip))
    (fun _ _ => junkCommutesWith_id _) (fun _ _ ρ _ => cleanOn_nil ρ)
    (fun _ _ => le_rfl)
  intro ρ hρ
  have hresult := h ρ hρ
  rw [eval_skip_fold, junkFoldL_id, ← rzChainCom_eq_fold] at hresult
  simpa using hresult

/-- The complete primer angle and address parameters, with no spectator-state restriction. -/
theorem dropRz_exponent_loop_bound_at (dim q : Nat) (hq : q < dim) (n j : Nat) :
    ApproxLowersUpToJunkOn [] (Com.cskip : BaseCom dim)
      (rzChainCom dim q (fun _ => -(Real.pi / (2 : ℝ) ^ j)) n) id
      ((n : ℝ) * (2 * (Real.pi / (2 : ℝ) ^ j))) := by
  have hp : 0 < Real.pi / (2 : ℝ) ^ j :=
    div_pos Real.pi_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j)
  simpa only [abs_neg, abs_of_pos hp] using dropRz_loop_at dim q hq
    (-(Real.pi / (2 : ℝ) ^ j)) n

#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_capsule
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_loop
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_exponent_loop_bound
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_three_exponent_not_exact
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_capsule_at
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_loop_at
#verify_clean FormalRV.Examples.Primer.RzDropApproximation.dropRz_exponent_loop_bound_at

end FormalRV.Examples.Primer.RzDropApproximation
