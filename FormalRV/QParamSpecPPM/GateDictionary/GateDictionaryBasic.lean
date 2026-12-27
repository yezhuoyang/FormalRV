import FormalRV.QParamSpecPPM.Certificates.PendingApproximation
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryMatrices

/-!
# Local source dictionaries for the production pending compiler

These equalities concern arbitrary full-register matrices. They translate the actual symbolic
rotation recipes through the existing bit-reversal dictionary and cancel only unit global
phases. Address bounds and distinct operands remain explicit local proof obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GateDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open Matrix

theorem ideal_x (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (xRotsSym q) ρ =
      c_eval (Com.embedU (BaseUCom.X (off + q.eval env aenv))) ρ := by
  have heval : (xRotsSym q).map (RotSym.eval env aenv off) =
      [⟨false, ⟨1⟩, [⟨off + q.eval env aenv, .x⟩]⟩] := by
    simp [xRotsSym, RotSym.eval, PReg.offset, nexpr_eval]
  unfold idealRotations
  rw [heval]
  simp only [RotN.denoteSeq, Matrix.one_mul, RotN.denote, RotN.theta, RAngleN.val,
    Bool.false_eq_true, ite_false, pow_one]
  rw [rotOf_pi_div_two, Matrix.mul_smul, Matrix.smul_mul, x_matrix_dictionary _ _ hq,
    unit_scalar_conjugation dim (-Complex.I) (by simp)]
  rfl

theorem ideal_x_signed (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (neg : Bool) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [⟨neg, .lit 1, [⟨q, .x, .q⟩]⟩] ρ =
      c_eval (Com.embedU (BaseUCom.X (off + q.eval env aenv))) ρ := by
  cases neg with
  | false => exact ideal_x dim env aenv off q hq ρ
  | true =>
    unfold idealRotations
    simp only [RotSym.eval, List.map, PReg.offset,
      nexpr_eval, List.mergeSort_singleton, RotN.denoteSeq, Matrix.one_mul,
      RotN.denote, RotN.theta, RAngleN.val, ite_true, pow_one]
    rw [rotOf_neg_pi_div_two, Matrix.mul_smul, Matrix.smul_mul,
      x_matrix_dictionary _ _ hq, unit_scalar_conjugation dim Complex.I (by simp)]
    rfl

theorem ideal_h (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (hRotsSym q) ρ =
      c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv))) ρ := by
  have hd : Dictionary.revPerm dim *
      RotN.denoteSeq dim ((hRotsSym q).map (RotSym.eval env aenv off)) *
        Dictionary.revPerm dim =
      (-Complex.I) • uc_eval (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim) := by
    rw [h_symbolic_ground, ExactQFTInPPM.denoteSeq_hRots dim _ hq,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_smul,
      Complex.ofReal_div, Complex.ofReal_ofNat, ← Dictionary.hadamard_dictionary dim _ hq]
  unfold idealRotations
  rw [hd, unit_scalar_conjugation dim (-Complex.I) (by simp)]
  rfl

theorem ideal_cx (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (c t : GExpr) (hc : off + c.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
    (hct : c.eval env aenv ≠ t.eval env aenv) (ρ : DensityMat dim) :
    idealRotations dim env aenv off (cxRotsSym c t) ρ =
      c_eval (Com.embedU (BaseUCom.CNOT (off + c.eval env aenv)
        (off + t.eval env aenv))) ρ := by
  have hb := DictBridge.bridge_CX env aenv off c t hct
  simp only [DictBridge.symAt, DictBridge.gndAt, gateRotsSym, GateS.eval] at hb
  rw [show DictBridge.toN = ofRot from funext toN_eq_ofRot] at hb
  unfold idealRotations
  rw [hb, FormalRV.Descent.RotN.denoteSeq_ofRot_map,
    cnot_rots_applyNat dim _ _ (by omega) hc ht]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Dictionary.cnot_dictionary dim _ _ hc ht
    (by omega), unit_scalar_conjugation dim (phaseC (Real.pi / 4))
      (FormalRV.QParamSpec.BasisForget.exp_unit (Real.pi / 4))]
  rfl

#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_x
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_x_signed
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_h
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ideal_cx

end FormalRV.QParamSpecPPM.GateDictionary
