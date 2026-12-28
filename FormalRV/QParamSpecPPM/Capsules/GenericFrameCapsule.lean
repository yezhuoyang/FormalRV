import FormalRV.QParamSpecPPM.GateDictionary.FrameDictionary
import FormalRV.QParamSpecPPM.Capsules.BuiltinRotationCapsules

/-!
# Generic data-Pauli frame capsules

This module gives generic data-Pauli frame capsules and the shared arbitrary-angle rotation
dictionary. Every frame is interpreted by the production frame circuit, and no residual data
correction is included in its resource map, which is the identity. The main results are
`idealRotation_data`, `frameMatrix_offset`, `depth_one_channel`, `depth_one` and
`depth_one_allocated`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericFrameCapsule

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.Descent.AngleDepth FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.GateDictionary
open Matrix

theorem revPerm_rotOf (dim : Nat) (θ : ℝ) (P : Square dim) :
    Dictionary.revPerm dim * rotOf θ P * Dictionary.revPerm dim =
      rotOf θ (Dictionary.revPerm dim * P * Dictionary.revPerm dim) := by
  simp only [rotOf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Dictionary.revPerm_mul_self]

/-- The actual symbolic evaluator, sorting and basis conversion produce this full-register
rotation, for every angle and either sign. Quarter/T/frame certificates share this lemma. -/
theorem idealRotation_data (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase : GExpr) (off : Nat) (r : RotSym)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off + f.qubit.eval env aenv)).Nodup)
    (hw : ∀ f ∈ r.axis, off + f.qubit.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [r] ρ =
      conjBy (rotOf (r.eval env aenv off).theta
        (frameMatrix aenv dim env ancBase (.lit off) r.axis)) ρ := by
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul, RotN.denote]
  rw [revPerm_rotOf, ← frameMatrix_rotSym_data aenv dim env ancBase off r hq hd hw]
  rfl

theorem frameMatrix_offset (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (P : List PFactorS) :
    frameMatrix aenv dim env ancBase off P =
      frameMatrix aenv dim env ancBase (.lit (off.eval env aenv)) P := by
  have he (f : PFactorS) : (wireOf ancBase off f).eval env aenv =
      (wireOf ancBase (.lit (off.eval env aenv)) f).eval env aenv := by
    cases hreg : f.reg <;> simp [wireOf, hreg, nexpr_eval]
  have hm : P.map (fun f ↦ pad_u dim ((wireOf ancBase off f).eval env aenv)
      (pauliMatrix f.kind)) = P.map (fun f ↦
        pad_u dim ((wireOf ancBase (.lit (off.eval env aenv)) f).eval env aenv)
          (pauliMatrix f.kind)) := List.map_congr_left (fun f _ => by rw [he])
  simp only [frameMatrix, hm]

theorem depth_one_channel (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (r : RotSym) (he : r.exp.eval env aenv = 1)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hw : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (ρ : DensityMat dim) :
    c_eval (frameCom aenv dim env ancBase off r.axis) ρ =
      idealRotations dim env aenv (off.eval env aenv) [r] ρ := by
  rw [frameCom_channel, idealRotation_data aenv dim env ancBase _ r hq hd hw,
    ← frameMatrix_offset]
  simp only [RotN.theta, RotSym.eval, RAngleN.val, he, pow_one]
  cases r.neg <;> simp only [Bool.false_eq_true, ↓reduceIte, rotOf_pi_div_two,
    rotOf_neg_pi_div_two, conjBy]
  · exact (unit_scalar_conjugation dim (-Complex.I) (by simp) _ ρ).symm
  · exact (unit_scalar_conjugation dim Complex.I (by simp) _ ρ).symm

theorem depth_one (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ancBase off : GExpr) (r : RotSym) (he : r.exp.eval env aenv = 1)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hw : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (W : List Nat) :
    FlushCertificate.Certificate dim env aenv (off.eval env aenv) [r] W
      (frameCom aenv dim env ancBase off r.axis) id 0 := by
  apply BuiltinRotationCapsules.exact_single
  intro ρ _
  exact depth_one_channel aenv dim env ancBase off r he hq hd hw ρ

theorem depth_one_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (r : RotSym)
    (hc : closedE r.exp = true) (he : r.exp.eval [] [] = 1) :
    AllocatedAs cfg st st aenv dim env (rotToPPM site r)
      (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis) := by
  rw [show rotToPPM site r = .frameP r.axis by simp [rotToPPM, hc, he]]
  exact ⟨_, _, rfl, frameCirc_lower aenv dim env cfg.ancBase cfg.dataOff r.axis,
    fun _ => rfl⟩

#verify_clean FormalRV.QParamSpecPPM.GenericFrameCapsule.idealRotation_data
#verify_clean FormalRV.QParamSpecPPM.GenericFrameCapsule.depth_one_channel
#verify_clean FormalRV.QParamSpecPPM.GenericFrameCapsule.depth_one
#verify_clean FormalRV.QParamSpecPPM.GenericFrameCapsule.depth_one_allocated

end FormalRV.QParamSpecPPM.GenericFrameCapsule
