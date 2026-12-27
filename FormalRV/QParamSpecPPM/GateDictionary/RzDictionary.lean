import FormalRV.QParamSpecPPM.Certificates.FlushCertificate
import FormalRV.QParamSpecPPM.Semantics.Approximation
import FormalRV.Descent.LadderProd
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpecPPM.Certificates.PendingCertificate

/-!
# The Rz gate and its parametric lowering rule

`rz_matrix_at` writes the Rz gate on wire `q` of any register as a diagonal matrix. From it come
the unit operator norm, the matrix drop error `‖Rz − 1‖ ≤ |θ|`, the density-channel drop bound
`dropRz_error_at` (`2|θ|`, with spectators arbitrary) and the non-expansive channel
`rz_channel_lipschitz_at`. The compiler's negative Z rotation has half the source phase angle. The
existing reversal permutation transports the rotation IR's basis convention to `BaseCom`; the
remaining scalar is a unit global phase and therefore cancels for every full-register density
matrix (`matrix_dictionary`, `ideal_rz`). Dropping one Rz is the flush certificate
`truncate_flush`. `GateDictionary`, `Capsules/BuiltinRotationCapsules`,
`ScopedPackets/RzTruncationPacket` and the primer's `Examples/Primer/RzDropApproximation` use
these facts.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RzDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## The Rz gate at any wire of any register -/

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
    simpa only [one_add_one_eq_two] using! add_le_add
      FormalRV.Descent.LadderProd.norm_one_le_one (rz_norm_le_one_at dim q hq θ)
  calc
    _ ≤ (|θ| * (‖(1 : DensityMat dim)‖ + ‖U‖)) * ‖ρ‖ := by
      simpa only [c_eval, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using! h
    _ ≤ (|θ| * 2) * ‖ρ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg θ)) (norm_nonneg _)
    _ = (2 * |θ|) * ‖ρ‖ := by rw [mul_comm |θ| 2]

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

/-! ## The lowering rule -/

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
    · simp only [hbit, ite_true, mul_neg, mul_one, sub_neg_eq_add, hpos, phaseC_add]
      congr 1
      ring
    · simp only [hbit, Bool.false_eq_true, ite_false, mul_one, hneg]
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
    simp [rzRotSym, RotSym.eval, nexpr_eval, PReg.offset]
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul, heval,
    RotN.denote, RotN.theta, RAngleN.val, ite_true]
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
      simpa using! rz_channel_lipschitz_at dim (off + q.eval env aenv) hq
        (-Real.pi / 2 ^ (k.eval env aenv)) σ τ)
  have hs : FlushCertificate.Certificate dim env aenv off [rzRotSym q k] []
      (Com.useq Com.cskip Com.cskip) id
      (2 * |(-Real.pi / 2 ^ (k.eval env aenv) : ℝ)|) := by
    simpa using! h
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

#verify_clean FormalRV.QParamSpecPPM.RzDictionary.rz_matrix_at
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.dropRz_error_at
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.rz_channel_lipschitz_at
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.matrix_dictionary
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.ideal_rz
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_certificate
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_merged_certificate
#verify_clean FormalRV.QParamSpecPPM.RzDictionary.truncate_flush

end FormalRV.QParamSpecPPM.RzDictionary
