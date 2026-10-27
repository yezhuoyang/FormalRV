import FormalRV.QParamSpecPPM.Amplification.ResourceAmplificationBounds

/-!
# Sharper bounds for recorded measurements on distinct wires

This module gives sharper bounds for recorded measurements on distinct wires: `dephase_bound`,
`recorded_channel` and `recorded_bound`, composed through `seq_bound` and `unitary_bound` into
`quarter_bound` and `quarter_lipschitz`. These are bounds for the actual channels, not an assumption that
arbitrary resetting channels contract the operator norm.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceContraction

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ResourceAmplification
open FormalRV.QParamSpecPPM.ResourceAmplificationBounds
open scoped Matrix.Norms.L2Operator

theorem split_twirl {dim : Nat} (P Q ρ : Square dim) :
    conjBy P ρ + conjBy Q ρ =
      (1 / 2 : ℂ) • (conjBy (P + Q) ρ + conjBy (P - Q) ρ) := by
  simp only [conjBy, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  module

theorem dephase_twirl (dim q : Nat) (hq : q < dim) (ρ : DensityMat dim) :
    conjBy (BaseUCom.proj q dim false) ρ + conjBy (BaseUCom.proj q dim true) ρ =
      (1 / 2 : ℂ) • (ρ + conjBy (pad_u dim q σz) ρ) := by
  rw [split_twirl]
  have hs : BaseUCom.proj q dim false + BaseUCom.proj q dim true = 1 := by
    change pad_u dim q proj0 + pad_u dim q proj1 = 1
    rw [← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hq]
  have hd : BaseUCom.proj q dim false - BaseUCom.proj q dim true = pad_u dim q σz := by
    change pad_u dim q proj0 - pad_u dim q proj1 = _
    rw [← pad_u_sub, proj0_sub_proj1]
  rw [hs, hd, conjBy_one]

theorem padZ_factor (dim q : Nat) (hq : q < dim) :
    conjugationFactor (pad_u dim q σz) = 1 := by
  unfold conjugationFactor
  rw [Matrix.l2_opNorm_conjTranspose, ← CStarRing.norm_star_mul_self]
  change ‖(pad_u dim q σz)ᴴ * pad_u dim q σz‖ = 1
  rw [padZ_conjTranspose, padZ_mul_padZ dim q hq, norm_one]

theorem dephase_bound (dim q : Nat) (hq : q < dim) (ρ : DensityMat dim) :
    ‖conjBy (BaseUCom.proj q dim false) ρ + conjBy (BaseUCom.proj q dim true) ρ‖ ≤
      ‖ρ‖ := by
  rw [dephase_twirl dim q hq]
  have h := twirl_bound (pad_u dim q σz) ρ
  rw [padZ_factor dim q hq] at h
  norm_num [norm_div] at h
  simpa only [smul_add] using h

theorem cnot_projectors (dim q r : Nat) (hqr : q ≠ r) :
    ueval_cnot dim q r * BaseUCom.proj q dim false = BaseUCom.proj q dim false ∧
    ueval_cnot dim q r * BaseUCom.proj q dim true =
      pad_u dim r σx * BaseUCom.proj q dim true := by
  have hc : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim r σx * pad_u dim q N =
      pad_u dim q N * pad_u dim r σx :=
    fun N ↦ pad_u_disjoint_comm' dim r q _ _ hqr.symm
  constructor
  · change (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim r σx) *
      pad_u dim q proj0 = pad_u dim q proj0
    rw [Matrix.add_mul, Matrix.mul_assoc, hc proj0, ← Matrix.mul_assoc,
      pad_u_mul_pad_u, pad_u_mul_pad_u, proj0_mul_proj0, proj1_mul_proj0, pad_u_zero]
    simp
  · change (pad_u dim q proj0 + pad_u dim q proj1 * pad_u dim r σx) *
      pad_u dim q proj1 = pad_u dim r σx * pad_u dim q proj1
    rw [Matrix.add_mul, Matrix.mul_assoc, hc proj1, ← Matrix.mul_assoc,
      pad_u_mul_pad_u, pad_u_mul_pad_u, proj0_mul_proj1, proj1_mul_proj1, pad_u_zero]
    simpa using (hc proj1).symm

theorem recorded_channel (dim q r : Nat) (hqr : q ≠ r) (ρ : DensityMat dim) :
    c_eval (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) ρ =
      conjBy (ueval_cnot dim q r)
        (conjBy (BaseUCom.proj q dim false) ρ + conjBy (BaseUCom.proj q dim true) ρ) := by
  rw [conjBy_add, ← conjBy_mul, ← conjBy_mul]
  rw [(cnot_projectors dim q r hqr).1, (cnot_projectors dim q r hqr).2,
    conjBy_mul, c_eval_meas_X_conj, add_comm]

theorem recorded_bound (dim q r : Nat) (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (ρ : DensityMat dim) :
    ‖c_eval (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip : BaseCom dim) ρ‖ ≤ ‖ρ‖ := by
  rw [recorded_channel dim q r hqr]
  have h := conjugation_bound_rw (ueval_cnot dim q r)
    (conjBy (BaseUCom.proj q dim false) ρ + conjBy (BaseUCom.proj q dim true) ρ)
  rw [← uc_eval_CNOT_eq,
    unitaryFactor_eq_one (BaseUCom.CNOT q r) (.app2 hq hr hqr), one_mul] at h
  exact h.trans (dephase_bound dim q hq ρ)

theorem seq_bound {dim : Nat} {A B : BaseCom dim}
    (hA : ∀ ρ, ‖c_eval A ρ‖ ≤ ‖ρ‖) (hB : ∀ ρ, ‖c_eval B ρ‖ ≤ ‖ρ‖)
    (ρ : DensityMat dim) : ‖c_eval (Com.useq A B) ρ‖ ≤ ‖ρ‖ :=
  (hB (c_eval A ρ)).trans (hA ρ)

theorem unitary_bound {dim : Nat} (U : BaseUCom dim) (hU : UCom.WellTyped dim U)
    (ρ : DensityMat dim) : ‖c_eval (Com.embedU U) ρ‖ ≤ ‖ρ‖ := by
  simpa only [factor, unitaryFactor_eq_one U hU, one_mul] using
    channel_bound (Com.embedU U) ρ

theorem quarter_command_bound (dim A rr r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr1 : r1 < dim) (ha : A ≠ rr) (hb : A ≠ r1)
    (ρ : DensityMat dim) : ‖c_eval (qrJunkCom dim A rr r1) ρ‖ ≤ ‖ρ‖ := by
  have hm := seq_bound (recorded_bound dim A rr hA hrr ha)
    (recorded_bound dim rr A hrr hA ha.symm)
  have hp : ∀ σ, ‖c_eval (prepYComC dim A) σ‖ ≤ ‖σ‖ := by
    intro σ
    simpa only [prepY_factor_eq_one dim A hA, one_mul] using
      channel_bound (prepYComC dim A) σ
  have hx := seq_bound (unitary_bound (BaseUCom.H A) (.app1 hA))
    (seq_bound (recorded_bound dim A r1 hA hr1 hb)
      (unitary_bound (BaseUCom.H A) (.app1 hA)))
  exact seq_bound hm (seq_bound hp hx) ρ

theorem quarter_bound (dim A rr r0 r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (ha : A ≠ rr) (hb : A ≠ r1) (ρ : DensityMat dim) :
    ‖qrJunk dim A rr r0 r1 ρ‖ ≤ ‖ρ‖ := by
  have h := mix_bound dim r0 (c_eval (qrJunkCom dim A rr r1) ρ)
  rw [mixFactor_eq_one dim r0 hr0, one_mul] at h
  exact h.trans (quarter_command_bound dim A rr r1 hA hrr hr1 ha hb ρ)

theorem quarter_lipschitz (dim A rr r0 r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (ha : A ≠ rr) (hb : A ≠ r1) (σ τ : DensityMat dim) :
    ‖qrJunk dim A rr r0 r1 σ - qrJunk dim A rr r0 r1 τ‖ ≤ ‖σ - τ‖ := by
  change ‖mixOn dim r0 (c_eval _ σ) - mixOn dim r0 (c_eval _ τ)‖ ≤ _
  rw [← mix_sub, ← c_eval_sub]
  exact quarter_bound dim A rr r0 r1 hA hrr hr0 hr1 ha hb (σ - τ)

#verify_clean dephase_bound
#verify_clean recorded_channel
#verify_clean recorded_bound
#verify_clean unitary_bound
#verify_clean quarter_command_bound
#verify_clean quarter_bound
#verify_clean quarter_lipschitz

end FormalRV.QParamSpecPPM.ResourceContraction
