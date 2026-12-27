import FormalRV.QParamSpecPPM.ScopedPackets.RzTruncationPacket

/-!
# Truncation of the controlled rotation in Shor's inverse QFT

This module packages the truncation of the controlled rotation used by Shor's inverse QFT as a channel and
resource rule. The matrix estimates are the controlled-Rz estimates. It defines `sourceCommand` and
proves `source`, `drop_error`, `channel_lipschitz`, `region` and `packet`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ControlledRzTruncation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.Descent.LadderProd
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def sourceCommand (dim q t k : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.controlled_Rz q t (-(Real.pi / (2 : ℝ) ^ k)))

theorem source (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (q t k : GExpr) :
    SourceExecution.At gs (sf + 2) ae dim env off (.ctrl q (.Rz t k))
      (sourceCommand dim (off + q.eval env ae) (off + t.eval env ae) (k.eval env ae)) :=
  fun _ ↦ rfl

theorem drop_error (dim q t : Nat) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t)
    (θ : ℝ) (ρ : DensityMat dim) :
    ‖c_eval Com.cskip ρ - c_eval (Com.embedU (BaseUCom.controlled_Rz q t θ)) ρ‖ ≤
      (2 * |θ|) * ‖ρ‖ := by
  let U : DensityMat dim := uc_eval (BaseUCom.controlled_Rz q t θ)
  have hδ : ‖(1 : DensityMat dim) - U‖ ≤ |θ| := by
    rw [norm_sub_rev]
    exact norm_uc_eval_controlled_Rz_sub_one q t hq ht hqt θ
  have h := norm_conjugation_sub_le (1 : DensityMat dim) U ρ hδ
  have hn : ‖(1 : DensityMat dim)‖ + ‖U‖ ≤ 2 := by
    simpa only [one_add_one_eq_two] using! add_le_add
      norm_one_le_one (norm_uc_eval_controlled_Rz_le_one q t hq ht hqt θ)
  calc
    _ ≤ (|θ| * (‖(1 : DensityMat dim)‖ + ‖U‖)) * ‖ρ‖ := by
      simpa only [c_eval, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using! h
    _ ≤ (|θ| * 2) * ‖ρ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg θ)) (norm_nonneg _)
    _ = (2 * |θ|) * ‖ρ‖ := by rw [mul_comm |θ| 2]

theorem channel_lipschitz (dim q t : Nat) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t)
    (θ : ℝ) (σ τ : DensityMat dim) :
    ‖c_eval (Com.embedU (BaseUCom.controlled_Rz q t θ)) σ -
      c_eval (Com.embedU (BaseUCom.controlled_Rz q t θ)) τ‖ ≤ ‖σ - τ‖ := by
  let U := uc_eval (BaseUCom.controlled_Rz q t θ : BaseUCom dim)
  have hn : ‖U‖ ≤ 1 := norm_uc_eval_controlled_Rz_le_one q t hq ht hqt θ
  change ‖U * σ * Uᴴ - U * τ * Uᴴ‖ ≤ ‖σ - τ‖
  have hs : U * σ * Uᴴ - U * τ * Uᴴ = U * (σ - τ) * Uᴴ := by noncomm_ring
  rw [hs]
  calc
    _ ≤ (‖U‖ * ‖σ - τ‖) * ‖Uᴴ‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖U‖ * ‖σ - τ‖) * ‖U‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (1 * ‖σ - τ‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hn
        (norm_nonneg _) (by positivity)
    _ = ‖σ - τ‖ := by simp

theorem region (dim D M cursor q t k : Nat) (hq : q < D) (ht : t < D) (hqt : q ≠ t)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    ApproximateRegionComposition.Capsule dim D M cursor cursor Com.cskip
      (sourceCommand dim q t k) id (RzTruncationPacket.error k) 1 1 1 := by
  have hqdim : q < dim := by omega
  have htdim : t < dim := by omega
  refine {
    ordered := le_refl _, record_after := hD, record_before := hcursor, syndrome_lt := hM
    lowering := ?_, source_fresh := ?_, commutes := fun _ _ _ ↦ rfl
    preserves_future := fun _ _ _ _ _ h ↦ h
    command_preserves := fun _ _ _ _ _ _ h ↦ h
    frame := fun _ _ _ _ ↦ rfl, resource_local := fun U _ ↦ resourceLocal_id U
    error_nonneg := (RzTruncationPacket.error_pos k).le
    target_amp_nonneg := zero_le_one, ideal_amp_nonneg := zero_le_one
    junk_amp_nonneg := zero_le_one
    target_bound := fun _ _ ↦ by simp [c_eval]
    ideal_lipschitz := ?_, junk_lipschitz := fun _ _ ↦ by simp }
  · intro ρ _
    simpa only [sourceCommand, RzTruncationPacket.error, id_eq, abs_neg,
      abs_of_pos (div_pos Real.pi_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k))] using!
      drop_error dim q t hqdim htdim hqt (-(Real.pi / (2 : ℝ) ^ k)) ρ
  · intro w hw
    simp only [sourceCommand, ComFresh, BaseUCom.controlled_Rz, BaseUCom.Rz,
      BaseUCom.CNOT, BaseUCom.is_fresh]
    omega
  · intro σ τ
    simpa only [sourceCommand, id_eq, one_mul] using!
      channel_lipschitz dim q t hqdim htdim hqt (-(Real.pi / (2 : ℝ) ^ k)) σ τ

theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q t k : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
    (ht : cfg.dataOff.eval env ae + t.eval env ae < D)
    (hqt : q.eval env ae ≠ t.eval env ae)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs (sf + 2) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.ctrl q (.Rz t k)) .nop Com.cskip
      (sourceCommand dim (cfg.dataOff.eval env ae + q.eval env ae)
        (cfg.dataOff.eval env ae + t.eval env ae) (k.eval env ae))
      id (RzTruncationPacket.error (k.eval env ae)) 1 1 1 :=
  ⟨source gs sf ae dim env _ q t k, AllocatedAs.nop cfg st ae dim env,
    region dim D M cursor _ _ _ hq ht (by omega) hD hcursor hM⟩

#verify_clean source
#verify_clean drop_error
#verify_clean channel_lipschitz
#verify_clean region
#verify_clean packet

end FormalRV.QParamSpecPPM.ControlledRzTruncation
