import FormalRV.QParamSpecPPM.FlushCertificate
import FormalRV.Examples.Primer.RzDropApproximation
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpecPPM.PendingCertificate

/-!
# The actual parametric Rz lowering rule

The compiler's negative Z rotation has half the source phase angle. The existing reversal
permutation transports the rotation IR's basis convention to `BaseCom`; the remaining scalar
is a unit global phase and therefore cancels for every full-register density matrix.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RzDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.Examples.Primer.RzDropApproximation
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Arbitrary-angle dictionary, with its precise global phase and unchanged wire address. -/
theorem matrix_dictionary (dim q : Nat) (hq : q < dim) (θ : ℝ) :
    Dictionary.revPerm dim * rotOf θ (axisMat dim [⟨q, PKind.z⟩]) *
        Dictionary.revPerm dim =
      phaseC (-θ) • uc_eval (BaseUCom.Rz (2 * θ) q : BaseUCom dim) := by
  rw [axisMat_single_z_diag dim q hq, rotOf_diagonal,
    Dictionary.revPerm_conj_diagonal, rz_matrix_at dim q hq]
  have hneg : (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I = phaseC (-θ) := by
    rw [phaseC_eq, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hpos : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I = phaseC θ := by
    rw [phaseC_eq]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [Dictionary.revFin_testBit dim i q hq]
    have hb : nat_to_funbool dim i.val q = i.val.testBit (dim - 1 - q) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rfl
    rw [hb]
    change _ = phaseC (-θ) * (if i.val.testBit (dim - 1 - q) then phaseC (2 * θ) else 1)
    by_cases hbit : i.val.testBit (dim - 1 - q)
    · simp only [hbit, if_true, mul_neg, mul_one, sub_neg_eq_add, hpos, phaseC_add]
      congr 1
      ring
    · simp only [hbit, Bool.false_eq_true, if_false, mul_one, hneg]
  · simp [hij]

/-- Unit global phases cancel on arbitrary matrices, including entangled spectator inputs. -/
theorem phase_conjugation (dim : Nat) (θ : ℝ) (U ρ : DensityMat dim) :
    (phaseC θ • U) * ρ * (phaseC θ • U)ᴴ = U * ρ * Uᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [show phaseC θ * star (phaseC θ) = 1 from
    FormalRV.QParamSpec.BasisForget.exp_unit θ, one_smul]

/-- The depth shift used by the actual compiler is exactly the source angle's halving. -/
theorem twice_half_angle (k : Nat) :
    2 * (-(Real.pi / (2 : ℝ) ^ (k + 1))) = -Real.pi / (2 : ℝ) ^ k := by
  rw [pow_succ]
  field_simp

/-- The actual `rzRotSym` recipe implements the source Rz channel exactly. -/
theorem ideal_rz (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q k : GExpr) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [rzRotSym q k] ρ =
      c_eval (Com.embedU (BaseUCom.Rz (-Real.pi / 2 ^ (k.eval env aenv))
        (off + q.eval env aenv))) ρ := by
  have heval : (rzRotSym q k).eval env aenv off =
      (⟨true, ⟨k.eval env aenv + 1⟩, [⟨off + q.eval env aenv, PKind.z⟩]⟩ : RotN) := by
    simp [rzRotSym, RotSym.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, PReg.offset]
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul, heval,
    RotN.denote, RotN.theta, RAngleN.val, if_true]
  rw [matrix_dictionary dim (off + q.eval env aenv) hq, phase_conjugation,
    twice_half_angle]
  rfl

/-- A single rotation cannot merge with a partner; this pins the actual two-pass merger. -/
theorem merge_singleton (ds : PauliAlgebra.DistinctWires) (r : RotSym) :
    RotMerge.mergeCliffords ds [r] = [r] := by
  simp [RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
    RotMerge.findPartner]

/-- Dropping one symbolic Rz is a single-rotation flush capsule with its derived error. -/
theorem truncate_certificate (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q k : GExpr) (hq : off + q.eval env aenv < dim) :
    FlushCertificate.Certificate dim env aenv off [rzRotSym q k] [] Com.cskip id
      (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) := by
  have hl : ∀ ρ : DensityMat dim, CleanOn dim [] ρ →
      ‖c_eval Com.cskip ρ - id (idealRotations dim env aenv off [rzRotSym q k] ρ)‖ ≤
        (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) * ‖ρ‖ := by
    intro ρ _
    rw [ideal_rz dim env aenv off q k hq]
    exact dropRz_error_at dim (off + q.eval env aenv) hq _ ρ
  have h := FlushCertificate.Certificate.snoc (rzRotSym q k)
    (W := []) (W₂ := []) (Cp₂ := Com.cskip) (J₂ := id) (K₁ := 1) (L₂ := 1)
    (FlushCertificate.Certificate.nil []) hl (fun _ ↦ rfl) (fun _ hρ ↦ hρ)
    (fun _ hρ ↦ hρ) (by positivity) zero_le_one
    (fun ρ _ ↦ by simp [c_eval]) (fun σ τ ↦ by
      simp only [id_eq, ideal_rz dim env aenv off q k hq]
      simpa using rz_channel_lipschitz_at dim (off + q.eval env aenv) hq
        (-Real.pi / 2 ^ (k.eval env aenv)) σ τ)
  have hs : FlushCertificate.Certificate dim env aenv off [rzRotSym q k] []
      (Com.useq Com.cskip Com.cskip) id
      (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) := by
    simpa using h
  exact hs.congr (fun _ ↦ rfl)

/-- The certificate is for the actual merger output, independently of allocation placement. -/
theorem truncate_merged_certificate (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ds : PauliAlgebra.DistinctWires) (q k : GExpr) (hq : off + q.eval env aenv < dim) :
    FlushCertificate.Certificate dim env aenv off
      (RotMerge.mergeCliffords ds [rzRotSym q k]) [] Com.cskip id
      (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) := by
  rw [merge_singleton]
  exact truncate_certificate dim env aenv off q k hq

/-- Local flush package for any pending allocation site whose run is this one Rz.
The actual synthesis/allocator pin is checked separately by the compilation certificate. -/
theorem truncate_flush (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (p : PendingRun) (q k : GExpr) (hrots : p.rots = [rzRotSym q k])
    (hq : off + q.eval env aenv < dim) :
    PendingCertificate.Flush dim env aenv off p [] Com.cskip id
      (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) := by
  refine ⟨fun axis ↦ axis = (rzRotSym q k).axis, ?_, ?_, ?_⟩
  · rw [hrots]
    exact truncate_merged_certificate dim env aenv off p.distinct q k hq
  · intro r hr
    rw [hrots, List.mem_singleton] at hr
    subst r
    rfl
  · exact RotMergeSoundness.axesCommute_sameAxis p.distinct _ (rzRotSym q k).axis
      (fun _ h ↦ h) dim env aenv off

#verify_clean FormalRV.QParamSpecPPM.RzDictionary.matrix_dictionary
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.ideal_rz
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_certificate
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_merged_certificate
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_flush

end FormalRV.QParamSpecPPM.RzDictionary
