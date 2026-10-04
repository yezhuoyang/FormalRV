import FormalRV.QParamSpecPPM.Capsules.BuiltinRotationCapsules
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryMatrices

/-!
# X-axis built-in capsules

The existing X-quarter encapsulation uses the same resource junk as the Z gadget. The only
additional dictionary work is transporting an X rotation through the established basis reversal
and the H-S-H identity. The actual allocator is pinned independently of this quantum argument.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.XRotationCapsules

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.BuiltinRotationCapsules
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.MeasureResetCore
open Matrix

/-- Basis reversal respects the existing Pauli-rotation formula. -/
theorem rev_conj_rotOf (dim : Nat) (θ : ℝ) (P : DensityMat dim) :
    Dictionary.revPerm dim * rotOf θ P * Dictionary.revPerm dim =
      rotOf θ (Dictionary.revPerm dim * P * Dictionary.revPerm dim) := by
  simp [rotOf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Dictionary.revPerm_mul_self]

/-- Padding respects the same rotation formula at every valid data wire. -/
theorem pad_rotOf (dim Q : Nat) (hQ : Q < dim) (θ : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim Q (rotOf θ P) = rotOf θ (pad_u dim Q P) := by
  simp [rotOf, pad_u_sub, pad_u_smul, pad_u_one hQ]

/-- The single-qubit H-S-H identity, reused under arbitrary full-register padding. -/
theorem quarter_x_matrix (dim Q : Nat) (hQ : Q < dim) :
    Dictionary.revPerm dim * rotOf (Real.pi / 4) (axisMat dim [⟨Q, .x⟩]) *
        Dictionary.revPerm dim =
      phaseC (-(Real.pi / 4)) • uc_eval
        (UCom.seq (BaseUCom.H Q)
          (UCom.seq (BaseUCom.Rz (Real.pi / 2) Q) (BaseUCom.H Q)) : BaseUCom dim) := by
  rw [rev_conj_rotOf, GateDictionary.x_matrix_dictionary dim Q hQ, uc_eval_X_eq,
    ← pad_rotOf dim Q hQ]
  have hconj : hMatrix * rotOf (Real.pi / 4) σz * hMatrix =
      rotOf (Real.pi / 4) σx := by
    simp [rotOf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hMatrix_mul_hMatrix, σi_eq_one, QuarterRotEncapsulation.hMatrix_σz_hMatrix]
  have hs : rotOf (Real.pi / 4) σz = phaseC (-(Real.pi / 4)) • sMatrix := dict_S
  rw [← hconj, hs, Matrix.mul_smul, Matrix.smul_mul, pad_u_smul,
    ← pad_u_mul_pad_u, ← pad_u_mul_pad_u]
  simp only [uc_eval, uc_eval_H_eq, uc_eval_Rz_half_pi, Matrix.mul_assoc]

/-- The symbolic X quarter rotation denotes the H-S-H data channel, with global phase removed. -/
theorem ideal_quarter_x (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [⟨false, .lit 2, [⟨q, .x, .q⟩]⟩] ρ =
      c_eval (Com.embedU
        (UCom.seq (BaseUCom.H (off + q.eval env aenv))
          (UCom.seq (BaseUCom.Rz (Real.pi / 2) (off + q.eval env aenv))
            (BaseUCom.H (off + q.eval env aenv))))) ρ := by
  unfold idealRotations
  have heval : (RotSym.eval env aenv off ⟨false, .lit 2, [⟨q, PKind.x, .q⟩]⟩) =
      (⟨false, ⟨2⟩, [⟨off + q.eval env aenv, PKind.x⟩]⟩ : RotN) := by
    simp [RotSym.eval, PReg.offset, nexpr_eval]
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul, heval,
    RotN.denote, RotN.theta, RAngleN.val, Bool.false_eq_true, if_false]
  norm_num only [pow_succ, pow_zero, one_mul]
  rw [quarter_x_matrix dim _ hq, RzDictionary.phase_conjugation]
  rfl

/-- The existing X-branch channel proof is now a singleton flush certificate. -/
theorem quarter_x (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (A M rr r0 r1 : Nat)
    (hw : QuarterWires dim (off + q.eval env aenv) A M rr r0 r1) :
    FlushCertificate.Certificate dim env aenv off
      [⟨false, .lit 2, [⟨q, .x, .q⟩]⟩] [M, rr, r0, r1]
      (quarterRotXComC dim (off + q.eval env aenv) A M rr r0 r1)
      (qrJunk dim A rr r0 r1) 0 := by
  apply exact_single
  intro ρ hρ
  rw [ideal_quarter_x dim env aenv off q hw.q_lt]
  exact quarterRotX_encapsulates dim _ A M rr r0 r1
    hw.q_lt hw.a_lt hw.m_lt hw.rr_lt hw.r0_lt hw.r1_lt hw.qa hw.qm hw.qrr hw.qr0 hw.qr1
    hw.am hw.arr hw.ar0 hw.ar1 hw.mrr hw.mr0 hw.mr1 hw.rr0 hw.rr1 hw.r01 ρ hρ

/-- The actual emitted X-quarter gadget lowers to the certified command at arbitrary
symbolic resource placement, and threads its two record bindings through the real allocator. -/
theorem quarter_x_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) :
    AllocatedAs cfg st (quarterAfter cfg st) aenv dim env
      (rotToPPM site ⟨false, .lit 2, [⟨q, .x, .q⟩]⟩)
      (quarterRotXComC dim (cfg.dataOff.eval env aenv + q.eval env aenv)
        (cfg.ancBase.eval env aenv + site.eval env aenv) (cfg.measAnc.eval env aenv)
        (cfg.mBase.eval env aenv + st.base.eval env aenv)
        (cfg.mBase.eval env aenv + (st.base.eval env aenv + 1))
        (cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1))) := by
  refine ⟨_, _, rfl, ?_, fun _ ↦ rfl⟩
  simp [Circ.mzInto, ToCirc.sGate, ToCirc.zGate, sdgGate, measPCircAtWire, frameCirc, pauliGate,
    toZBasis, fromZBasis, wireOf, Circ.toBaseCom, nexpr_eval, quarterRotXComC,
    mzIntoComC, prepYComC, measP2XComC, measP1ComC, corrXComC]

#verify_clean FormalRV.QParamSpecPPM.XRotationCapsules.quarter_x_matrix
#verify_clean FormalRV.QParamSpecPPM.XRotationCapsules.ideal_quarter_x
#verify_clean FormalRV.QParamSpecPPM.XRotationCapsules.quarter_x
#verify_clean FormalRV.QParamSpecPPM.XRotationCapsules.quarter_x_allocated

end FormalRV.QParamSpecPPM.XRotationCapsules
