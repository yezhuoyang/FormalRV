import FormalRV.Descent.LadderProd
import FormalRV.Shor.Program.GateLangLower

set_option autoImplicit false

/-!
# The bodies a record parity admits are their own inverses

`X`, `CX` and the lowered `CZ` (`controlled_Rz` at `-π`) square to the identity, so each is its own
inverse as a channel.  This is what lets the per-record chain collapse to one application at the
parity (`ObsParity.lean`).
-/

namespace FormalRV.Descent.Passes.ParityInvolution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open Matrix

/-- A unitary whose square is the identity is, as a channel, its own inverse. -/
theorem c_eval_embedU_invol {dim : Nat} (u : BaseUCom dim) (h : uc_eval u * uc_eval u = 1)
    (ρ : DensityMat dim) : c_eval (Com.embedU u) (c_eval (Com.embedU u) ρ) = ρ := by
  show uc_eval u * (uc_eval u * ρ * (uc_eval u)ᴴ) * (uc_eval u)ᴴ = ρ
  have h' : (uc_eval u)ᴴ * (uc_eval u)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one]
  calc uc_eval u * (uc_eval u * ρ * (uc_eval u)ᴴ) * (uc_eval u)ᴴ
      = (uc_eval u * uc_eval u) * ρ * ((uc_eval u)ᴴ * (uc_eval u)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h, h', Matrix.one_mul, Matrix.mul_one]

theorem X_sq {dim q : Nat} (hq : q < dim) :
    uc_eval (BaseUCom.X q : BaseUCom dim) * uc_eval (BaseUCom.X q) = 1 := by
  have := X_X_id (dim := dim) q
  rw [← uc_eval_ID_eq_one hq]
  exact this

theorem CNOT_sq {dim i j : Nat} (hi : i < dim) (hj : j < dim) (hij : i ≠ j) :
    uc_eval (BaseUCom.CNOT i j : BaseUCom dim) * uc_eval (BaseUCom.CNOT i j) = 1 :=
  CNOT_CNOT_eq_one dim i j hi hj hij

/-- `e^{-iπ}` squared is one. -/
theorem exp_neg_pi_sq : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  have : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show (((-Real.pi : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [this]; norm_num

/-- ★ The lowered `CZ` squares to the identity. -/
theorem CZ_sq {dim q t : Nat} (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    uc_eval (BaseUCom.controlled_Rz q t (-Real.pi) : BaseUCom dim)
      * uc_eval (BaseUCom.controlled_Rz q t (-Real.pi)) = 1 := by
  rw [FormalRV.Descent.LadderProd.uc_eval_controlled_Rz_diagonal q t hq ht hqt, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  unfold FormalRV.Descent.LadderProd.crzDiag
  split
  · exact exp_neg_pi_sq
  · norm_num

#verify_clean c_eval_embedU_invol
#verify_clean CZ_sq

end FormalRV.Descent.Passes.ParityInvolution
