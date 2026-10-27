import FormalRV.QParamPPM.T.TInjectionAlgebra
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.QParamPPM.ToCirc

/-!
# The actual T-state preparation and its full-register invariant

The source of the magic-state invariant is the emitted `H ; T† ; Z ; S†` command. Reset
support is explicit, and padding leaves every spectator wire unrestricted.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TPreparation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Shor.Program.GateLang
open Matrix Complex

noncomputable def phasePrep (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotation 0 0 θ * hMatrix * proj0

theorem phasePrep_invariant (θ : ℝ) :
    σx * phasePrep θ = (Real.cos θ : ℂ) • phasePrep θ +
      ((Real.sin θ : ℂ) * I) • (σz * phasePrep θ) := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hexp : Complex.exp ((θ : ℂ) * I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [Complex.exp_mul_I]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phasePrep, rotation, hMatrix, proj0, σx, σz, Matrix.mul_apply,
      Fin.sum_univ_two, hexp] <;> ring_nf
  simp only [I_sq]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at hcs
  linear_combination -(Real.sqrt 2 : ℂ) / 2 * hcs

theorem phasePrep_half_angle (θ : ℝ) :
    σx * phasePrep (2 * θ) =
      ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • phasePrep (2 * θ) +
        (2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * I) •
          (σz * phasePrep (2 * θ)) := by
  rw [phasePrep_invariant, Real.cos_two_mul', Real.sin_two_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 2
  ring

noncomputable def prepT : Matrix (Fin 2) (Fin 2) ℂ := tMatrix * hMatrix * proj0

theorem prepT_eq_phasePrep : prepT = phasePrep (2 * (Real.pi / 8)) := by
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
  simp [prepT, phasePrep, rotation_T]

theorem prepT_invariant :
    σx * prepT =
      ((Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2) • prepT +
      (2 * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) * I) •
        (σz * prepT) := by
  rw [prepT_eq_phasePrep]
  exact phasePrep_half_angle _

/-- The concrete command returned by the production T-preparation leaf after its reset. -/
noncomputable def prepTCom (dim A : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (2 : ℕ))) A))
      (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) A))
        (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : ℕ))) A))))

theorem uc_eval_Rz_lit2 (dim A : Nat) :
    uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (2 : ℕ))) A : BaseUCom dim) =
      pad_u dim A (rotation 0 0 (-(Real.pi / 4))) := by
  change pad_u dim A (rotation 0 0 _) = _
  norm_num

theorem sMatrix_mul_tdag_rotation :
    sMatrix * rotation 0 0 (-(Real.pi / 4)) = tMatrix := by
  rw [← rotation_S, rotation_Rz_compose,
    show Real.pi / 2 + -(Real.pi / 4) = Real.pi / 4 by ring, rotation_T]

theorem prepT_channel (dim A : Nat) (ρ : DensityMat dim) (hρ : SuppAt dim A false ρ) :
    c_eval (prepTCom dim A) ρ = conjBy (pad_u dim A prepT) ρ := by
  unfold prepTCom
  simp only [c_eval_useq]
  rw [c_eval_embedU_conj, c_eval_embedU_conj, c_eval_embedU_conj, c_eval_embedU_conj,
    uc_eval_H_eq, uc_eval_Rz_lit0, uc_eval_Rz_lit1, uc_eval_Rz_lit2,
    ← conjBy_mul, ← conjBy_mul, ← conjBy_mul,
    pad_u_mul_pad_u, pad_u_mul_pad_u, pad_u_mul_pad_u,
    sdgMatrix_mul_σz, sMatrix_mul_tdag_rotation]
  have hclean : conjBy (BaseUCom.proj A dim false) ρ = ρ := suppAt_conjBy_eq hρ
  rw [proj_false_eq_pad] at hclean
  conv_lhs => rw [← hclean]
  rw [← conjBy_mul, pad_u_mul_pad_u]
  rfl

theorem prepT_pin (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (ancBase a : GExpr) :
    ((ToCirc.prepCirc ancBase a .tState).bind
      (fun c ↦ c.toBaseCom aenv dim env 0)) =
        some (prepTCom dim ((ancBase.eval env aenv) + a.eval env aenv)) := by
  simp [ToCirc.prepCirc, ToCirc.tGate, ToCirc.tdgGate, ToCirc.sGate, ToCirc.zGate,
    ToCirc.sdgGate, Circ.toBaseCom, prepTCom, nexpr_eval]

theorem pad_prepT_invariant (dim A : Nat) :
    pad_u dim A σx * pad_u dim A prepT =
      ((Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2) •
        pad_u dim A prepT +
      (2 * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) * I) •
        (pad_u dim A σz * pad_u dim A prepT) := by
  rw [pad_u_mul_pad_u, prepT_invariant, pad_u_add, pad_u_smul, pad_u_smul,
    pad_u_mul_pad_u]

theorem eighth_cos_ne_zero : (Real.cos (Real.pi / 8) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩)

theorem eighth_sin_ne_zero : (Real.sin (Real.pi / 8) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]))

open FormalRV.PauliRotation

/-- Discharges the abstract injection hypotheses from the physical prepared ancilla. `C` is
any involutive data observable disjoint from the ancilla's X and Z operators. -/
theorem corrected_prepared_branch (dim A : Nat) (hA : A < dim) (C : Square dim)
    (hC : C * C = 1)
    (hCZ : C * pad_u dim A σz = pad_u dim A σz * C)
    (hCX : C * pad_u dim A σx = pad_u dim A σx * C) (o₀ o₁ : Bool) :
    (if o₀ then rotOf (Real.pi / 4) C else 1) *
      ((if o₁ then C else 1) * (projHalf (pad_u dim A σx) o₁ *
        (projHalf (pad_u dim A σz * C) o₀ * pad_u dim A prepT))) =
      TInjectionAlgebra.branchAmplitude (Real.cos (Real.pi / 8))
        (Real.sin (Real.pi / 8)) o₀ o₁ •
          (rotOf (Real.pi / 8) C * (projHalf (pad_u dim A σx) o₁ * pad_u dim A prepT)) := by
  have hAA : (pad_u dim A σz * C) * (pad_u dim A σz * C) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCZ, Matrix.mul_assoc,
      hC, Matrix.mul_one, padZ_mul_padZ dim A hA]
  have hAB : (pad_u dim A σz * C) * pad_u dim A σx =
      -(pad_u dim A σx * (pad_u dim A σz * C)) := by
    rw [Matrix.mul_assoc, hCX, ← Matrix.mul_assoc, pad_u_mul_pad_u]
    rw [← Matrix.mul_assoc, pad_u_mul_pad_u, σx_mul_σz_eq_neg, pad_u_neg,
      Matrix.neg_mul]
    exact (neg_neg _).symm
  have hCA : C * (pad_u dim A σz * C) = (pad_u dim A σz * C) * C := by
    rw [← Matrix.mul_assoc, hCZ]
  have hCW : C * ((pad_u dim A σz * C) * pad_u dim A prepT) =
      pad_u dim A σz * pad_u dim A prepT := by
    rw [← Matrix.mul_assoc, hCA, Matrix.mul_assoc (pad_u dim A σz) C C,
      hC, Matrix.mul_one]
  have hT := pad_prepT_invariant dim A
  rw [← hCW] at hT
  have ht := TInjectionAlgebra.corrected_branch_operator (Real.pi / 8)
    eighth_cos_ne_zero eighth_sin_ne_zero hAA hC hAB hCA hT o₀ o₁
  simpa only [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using ht

#verify_clean FormalRV.QParamPPM.TPreparation.corrected_prepared_branch
#verify_clean FormalRV.QParamPPM.TPreparation.prepT_invariant
#verify_clean FormalRV.QParamPPM.TPreparation.prepT_channel
#verify_clean FormalRV.QParamPPM.TPreparation.prepT_pin

end FormalRV.QParamPPM.TPreparation
