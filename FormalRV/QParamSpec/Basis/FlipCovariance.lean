import FormalRV.QParamSpec.Basis.RecordMixture
import FormalRV.QPE.ControlledGates

/-!
# Channels that commute with an `X` flip on a record wire

`XCov dim w C` says the channel `C` does not see an `X` on wire `w`:
`c_eval C (xConj dim w ρ) = xConj dim w (c_eval C ρ)`. Such a channel carries a record band's
uniform mixture through unchanged (`cEval_mix`), which is how a record left mixed by an earlier
release survives every later command that never touches it. `XCov` is closed under `skip` and
sequencing and holds for a measurement on another wire (`XCov_skip`, `XCov_useq`, `XCov_meas`); a
unitary that commutes with the flip is covariant (`XCov_embedU`), and so are `H`, `X`, `CNOT` and
`CCX` off the flipped wire (`XCov_H`, `XCov_X`, `XCov_CNOT`, `XCov_CCX`, from `X_CNOTg`, `X_CCXg`
and `uc_eval_app1_comm`). `Hoare/Record/RecordCovariance` adds the lowered cells (a measured copy,
`Rz`, `CZ`, an ascending loop); `Hoare/MixAction`, the Lookup example and the paper audits use
these facts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.Basis

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action)
open Matrix

/-! ## §1 An `X` on a wire commutes with gates off it -/

/-- An `X` on a wire `w` commutes with a `CNOT` that does not touch `w`. -/
theorem X_CNOTg (dim w a b : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
      = uc_eval (BaseUCom.CNOT a b : BaseUCom dim) * uc_eval (BaseUCom.X w : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CNOT_proved dim a b f ha hb hab, f_to_vec_X_uc_eval dim w hw,
    f_to_vec_X_uc_eval dim w hw f, f_to_vec_CNOT_proved dim a b _ ha hb hab,
    update_neq _ _ _ _ hwb, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb)]
  exact congrArg _ (update_comm f b w _ _ (Ne.symm hwb))

/-- An `X` on a wire `w` commutes with a `CCX` that does not touch `w`. -/
theorem X_CCXg (dim w a b c : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * uc_eval (BaseUCom.CCX a b c : BaseUCom dim)
      = uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * uc_eval (BaseUCom.X w : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CCX dim a b c f ha hb hc hab hac hbc, f_to_vec_X_uc_eval dim w hw,
    f_to_vec_X_uc_eval dim w hw f, f_to_vec_CCX dim a b c _ ha hb hc hab hac hbc,
    update_neq _ _ _ _ hwc, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb),
    update_neq _ _ _ _ (Ne.symm hwc)]
  exact congrArg _ (update_comm f c w _ _ (Ne.symm hwc))

/-! ## §2 Covariance, and the mixture it preserves -/

/-- covariance: the channel `C` does not see an `X` on wire `w`. -/
def XCov (dim w : Nat) (C : BaseCom dim) : Prop :=
  ∀ ρ : DensityMat dim, c_eval C (xConj dim w ρ) = xConj dim w (c_eval C ρ)

/-- Multiplying by matrices that commute with the `X` pad on `w` commutes with `xConj` on `w`. -/
theorem sandwich_xConj (dim w : Nat) (M N : Square dim)
    (hM : M * pad_u dim w σx = pad_u dim w σx * M)
    (hN : N * pad_u dim w σx = pad_u dim w σx * N) (ρ : DensityMat dim) :
    M * (xConj dim w ρ) * N = xConj dim w (M * ρ * N) := by
  have e1 : M * (pad_u dim w σx * ρ * pad_u dim w σx) * N
      = (M * pad_u dim w σx) * ρ * (pad_u dim w σx * N) := by simp only [Matrix.mul_assoc]
  have e2 : pad_u dim w σx * (M * ρ * N) * pad_u dim w σx
      = (pad_u dim w σx * M) * ρ * (N * pad_u dim w σx) := by simp only [Matrix.mul_assoc]
  show M * (pad_u dim w σx * ρ * pad_u dim w σx) * N
      = pad_u dim w σx * (M * ρ * N) * pad_u dim w σx
  rw [e1, e2, hM, hN]

/-- Conjugating by a matrix that commutes with the `X` pad on `w` commutes with `xConj` on `w`. -/
theorem conj_xConj (dim w : Nat) (M : Square dim)
    (hM : M * pad_u dim w σx = pad_u dim w σx * M) (ρ : DensityMat dim) :
    M * (xConj dim w ρ) * M = xConj dim w (M * ρ * M) := by
  have e1 : M * (pad_u dim w σx * ρ * pad_u dim w σx) * M
      = (M * pad_u dim w σx) * ρ * (pad_u dim w σx * M) := by simp only [Matrix.mul_assoc]
  have e2 : pad_u dim w σx * (M * ρ * M) * pad_u dim w σx
      = (pad_u dim w σx * M) * ρ * (M * pad_u dim w σx) := by simp only [Matrix.mul_assoc]
  show M * (pad_u dim w σx * ρ * pad_u dim w σx) * M
      = pad_u dim w σx * (M * ρ * M) * pad_u dim w σx
  rw [e1, e2, hM]

/-- `skip` is covariant under every flip. -/
theorem XCov_skip (dim w : Nat) : XCov dim w (Com.cskip : BaseCom dim) := fun ρ => by
  rw [FormalRV.Framework.BaseCom.c_eval_skip, FormalRV.Framework.BaseCom.c_eval_skip]

/-- Two covariant commands in sequence are covariant. -/
theorem XCov_useq (dim w : Nat) (C1 C2 : BaseCom dim) (h1 : XCov dim w C1) (h2 : XCov dim w C2) :
    XCov dim w (Com.useq C1 C2) := fun ρ => by
  rw [FormalRV.Framework.BaseCom.c_eval_useq, h1, h2,
    FormalRV.Framework.BaseCom.c_eval_useq]

/-- A unitary that commutes with the `X` pad on `w` is covariant under a flip on `w`. -/
theorem XCov_embedU (dim w : Nat) (U : BaseUCom dim)
    (hU : uc_eval U * pad_u dim w σx = pad_u dim w σx * uc_eval U) :
    XCov dim w (Com.embedU U) := fun ρ => by
  have hU' : (uc_eval U)ᴴ * pad_u dim w σx = pad_u dim w σx * (uc_eval U)ᴴ := by
    have h := congrArg (fun M : Square dim => Mᴴ) hU
    simp only [Matrix.conjTranspose_mul, pad_u_conjTranspose, σx_conjTranspose] at h
    exact h.symm
  show uc_eval U * (xConj dim w ρ) * (uc_eval U)ᴴ = xConj dim w (uc_eval U * ρ * (uc_eval U)ᴴ)
  exact sandwich_xConj dim w _ _ hU hU' ρ

/-- A measurement on another wire, with covariant branches, is covariant under a flip on `w`. -/
theorem XCov_meas (dim w m : Nat) (T E : BaseCom dim) (hwm : w ≠ m)
    (hT : XCov dim w T) (hE : XCov dim w E) :
    XCov dim w (Com.meas m T E) := fun ρ => by
  have hcomm : ∀ b : Bool, BaseUCom.proj m dim b * pad_u dim w σx
      = pad_u dim w σx * BaseUCom.proj m dim b := by
    intro b
    rw [proj_eq_pad]
    exact pad_u_disjoint_comm' dim m w _ σx (Ne.symm hwm)
  rw [FormalRV.Framework.BaseCom.c_eval_meas, FormalRV.Framework.BaseCom.c_eval_meas,
    BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  rw [conj_xConj dim w _ (hcomm true), conj_xConj dim w _ (hcomm false), hT, hE, xConj_add]

/-- A command covariant under a flip on every record wire maps the mixture of `A` to the mixture of its image of `A`. -/
theorem cEval_mix (dim : Nat) (C : BaseCom dim) : ∀ (ws : List Nat) (A B : DensityMat dim),
    (∀ w ∈ ws, XCov dim w C) → c_eval C A = B → c_eval C (mix dim ws A) = mix dim ws B
  | [],     A, B, _, hA => by rw [mix_nil, mix_nil, hA]
  | w :: t, A, B, h, hA => by
      rw [mix_cons, mix_cons, FormalRV.Framework.BaseCom.c_eval_add,
        h w (by simp) (mix dim t A),
        cEval_mix dim C t A B (fun u hu => h u (by simp [hu])) hA]

/-! ## §3 The gate-level covariance facts -/

/-- A one-wire gate on `q` commutes with any pad on another wire `w`. -/
theorem uc_eval_app1_comm (dim q w : Nat) (U : BaseUnitary 1) (hqw : q ≠ w)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (UCom.app1 U q : BaseUCom dim) * pad_u dim w B
      = pad_u dim w B * uc_eval (UCom.app1 U q : BaseUCom dim) := by
  cases U with
  | R θ φ lam => exact pad_u_disjoint_comm' dim q w (rotation θ φ lam) B hqw

/-- `H` on another wire is covariant under a flip on `w`. -/
theorem XCov_H (dim w q : Nat) (h : w ≠ q) : XCov dim w (Com.embedU (BaseUCom.H q)) :=
  XCov_embedU dim w _ (uc_eval_app1_comm dim q w BaseUCom.U_H (Ne.symm h) σx)

/-- `X` on another wire is covariant under a flip on `w`. -/
theorem XCov_X (dim w q : Nat) (h : w ≠ q) : XCov dim w (Com.embedU (BaseUCom.X q)) :=
  XCov_embedU dim w _ (uc_eval_app1_comm dim q w BaseUCom.U_X (Ne.symm h) σx)

/-- A `CNOT` off the wire `w` is covariant under a flip on `w`. -/
theorem XCov_CNOT (dim w a b : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    XCov dim w (Com.embedU (BaseUCom.CNOT a b : BaseUCom dim)) := by
  refine XCov_embedU dim w _ ?_
  rw [← uc_eval_X_eq]
  exact (X_CNOTg dim w a b hw ha hb hab hwa hwb).symm

/-- A `CCX` off the wire `w` is covariant under a flip on `w`. -/
theorem XCov_CCX (dim w a b c : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    XCov dim w (Com.embedU (BaseUCom.CCX a b c : BaseUCom dim)) := by
  refine XCov_embedU dim w _ ?_
  rw [← uc_eval_X_eq]
  exact (X_CCXg dim w a b c hw ha hb hc hab hac hbc hwa hwb hwc).symm

end FormalRV.QParamSpec.Basis

#verify_clean FormalRV.QParamSpec.Basis.X_CNOTg
#verify_clean FormalRV.QParamSpec.Basis.X_CCXg
#verify_clean FormalRV.QParamSpec.Basis.XCov_embedU
#verify_clean FormalRV.QParamSpec.Basis.XCov_meas
#verify_clean FormalRV.QParamSpec.Basis.cEval_mix
#verify_clean FormalRV.QParamSpec.Basis.XCov_CNOT
#verify_clean FormalRV.QParamSpec.Basis.XCov_CCX
