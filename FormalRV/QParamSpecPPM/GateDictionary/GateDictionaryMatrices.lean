import FormalRV.QParamPPM.DictBridge
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Verifier.ProofGate

/-!
# Exact matrix dictionary for every production source gate

The symbolic recipes are interpreted by the existing rotation semantics. Bounds and distinct
operands are explicit, and the bit-reversal permutation reconciles the two basis conventions.
The CCZ phase polynomial is proved for arbitrary operand order, including unsorted parameters.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GateDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open Matrix
theorem unit_scalar_conjugation (dim : Nat) (z : ℂ) (hz : z * star z = 1)
    (U ρ : DensityMat dim) :
    (z • U) * ρ * (z • U)ᴴ = U * ρ * Uᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hz, one_smul]

theorem x_matrix_dictionary (dim q : Nat) (hq : q < dim) :
    Dictionary.revPerm dim * axisMat dim [⟨q, .x⟩] * Dictionary.revPerm dim =
      uc_eval (BaseUCom.X q : BaseUCom dim) := by
  symm
  apply FormalRV.Framework.matrix_eq_of_f_to_vec
  intro f
  have hv := funbool_to_nat_lt dim f
  have hw := bitReverseVal_lt dim (funbool_to_nat dim f)
  have hx : bitReverseVal dim (funbool_to_nat dim f) ^^^ 2 ^ q < 2 ^ dim :=
    Nat.xor_lt_two_pow hw (Nat.pow_lt_pow_right (by norm_num) hq)
  rw [f_to_vec_X_uc_eval dim q hq, Matrix.mul_assoc, Matrix.mul_assoc]
  change _ = Dictionary.revPerm dim * (axisMat dim [⟨q, .x⟩] *
    (Dictionary.revPerm dim * basis_vector (2 ^ dim) (funbool_to_nat dim f)))
  rw [Dictionary.revPerm_mul_basis dim _ hv, Dictionary.axisMat_x_mul_basis dim q _ hq hw,
    Dictionary.revPerm_mul_basis dim _ hx,
    Dictionary.revPerm_flip_funbool dim q hq f (!(f q)) rfl]
  rfl

theorem h_symbolic_ground (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    (hRotsSym q).map (RotSym.eval env aenv off) =
      ExactQFTInPPM.hRots (off + q.eval env aenv) := by
  simp [hRotsSym, RotSym.eval, PReg.offset, nexpr_eval, ExactQFTInPPM.hRots,
    hGate, rot1, ofRot, ofRAngle]

theorem toN_eq_ofRot (r : Rot) : DictBridge.toN r = ofRot r := by
  cases r with
  | mk neg angle axis => cases angle <;> rfl

theorem kindFn_all_z (P : PauliProduct) (hz : ∀ f ∈ P, f.kind = .z) (i : Nat) :
    kindFn P i = if ∃ f ∈ P, f.qubit = i then FormalRV.BQCode.Pauli.Z
      else FormalRV.BQCode.Pauli.I := by
  induction P with
  | nil => simp [kindFn]
  | cons f P ih =>
    have hf := hz f List.mem_cons_self
    have ht : ∀ g ∈ P, g.kind = .z := fun g hg ↦ hz g (List.mem_cons_of_mem f hg)
    by_cases hfi : f.qubit = i
    · simp [kindFn, List.find?_cons, hfi, hf, pkindToBQ]
    · have htail : kindFn (f :: P) i = kindFn P i := by
        simp [kindFn, List.find?_cons, hfi]
      rw [htail, ih ht]
      simp [hfi]

theorem axisMat_z_perm (dim : Nat) {P Q : PauliProduct}
    (hp : P.Perm Q) (hz : ∀ f ∈ P, f.kind = .z) : axisMat dim P = axisMat dim Q := by
  unfold axisMat
  congr 1
  funext i
  rw [kindFn_all_z P hz, kindFn_all_z Q (fun f hf ↦ hz f (hp.mem_iff.mpr hf))]
  simp only [hp.mem_iff]

theorem axisMat_z_sort (dim : Nat) (P : PauliProduct) (hz : ∀ f ∈ P, f.kind = .z) :
    axisMat dim (P.mergeSort (fun a b ↦ decide (a.qubit ≤ b.qubit))) = axisMat dim P := by
  exact (axisMat_z_perm dim (List.mergeSort_perm P _) (fun f hf ↦
    hz f ((List.mergeSort_perm P _).mem_iff.mp hf)))

theorem axisMat_zz_unordered (dim a b : Nat) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) :
    axisMat dim [⟨a, .z⟩, ⟨b, .z⟩] =
      Matrix.diagonal (fun m : Fin (2 ^ dim) ↦ zsgn a m * zsgn b m) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact axisMat_zz_diag dim a b h hb
  · rw [axisMat_z_perm dim (List.Perm.swap _ _ []) (by simp)]
    rw [axisMat_zz_diag dim b a h ha]
    congr 1
    funext m
    exact mul_comm _ _

theorem axisMat_zzz_unordered (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    axisMat dim [⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩] =
      Matrix.diagonal (fun m : Fin (2 ^ dim) ↦ zsgn a m * zsgn b m * zsgn c m) := by
  have hperm : ([⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩] : PauliProduct).Perm
      [⟨(sort3 a b c).1, .z⟩, ⟨(sort3 a b c).2.1, .z⟩,
        ⟨(sort3 a b c).2.2, .z⟩] := by
    unfold sort3
    split_ifs <;> simp only <;> apply List.perm_iff_count.mpr <;>
      intro f <;> simp [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  obtain ⟨hxy, hyz, hmax⟩ := sort3_spec a b c hab hac hbc
  rw [axisMat_z_perm dim hperm (by simp), axisMat_zzz_diag dim _ _ _ hxy hyz (by omega)]
  congr 1
  funext m
  unfold sort3
  split_ifs <;> simp only <;> ring

theorem axisMat_zpair_sort (dim a b : Nat) :
    axisMat dim ([⟨a, .z⟩, ⟨b, .z⟩].mergeSort
      (fun a b ↦ decide (a.qubit ≤ b.qubit))) = axisMat dim [⟨a, .z⟩, ⟨b, .z⟩] :=
  axisMat_z_sort dim _ (by simp)

theorem axisMat_ztriple_sort (dim a b c : Nat) :
    axisMat dim ([⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩].mergeSort
      (fun a b ↦ decide (a.qubit ≤ b.qubit))) = axisMat dim [⟨a, .z⟩, ⟨b, .z⟩, ⟨c, .z⟩] :=
  axisMat_z_sort dim _ (by simp)

theorem ccz_symbolic_denote (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b c : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hc : off + c.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hac : a.eval env aenv ≠ c.eval env aenv)
    (hbc : b.eval env aenv ≠ c.eval env aenv) :
    RotN.denoteSeq dim ((cczRotsSym a b c).map (RotSym.eval env aenv off)) =
      phaseC (-(Real.pi / 8)) •
        cczMat dim (off + a.eval env aenv) (off + b.eval env aenv)
          (off + c.eval env aenv) := by
  simp only [cczRotsSym, List.map_cons, List.map_nil, RotN.denoteSeq,
    Matrix.one_mul, RotSym.eval, List.map, PReg.offset, nexpr_eval,
    List.mergeSort_singleton, List.mergeSort_nil, RotN.denote, RotN.theta, RAngleN.val]
  simp only [Bool.false_eq_true, ite_false, ite_true, axisMat_zpair_sort, axisMat_ztriple_sort]
  rw [axisMat_single_z_diag dim _ ha, axisMat_single_z_diag dim _ hb,
    axisMat_single_z_diag dim _ hc, axisMat_zz_unordered dim _ _ ha hb (by omega),
    axisMat_zz_unordered dim _ _ ha hc (by omega),
    axisMat_zz_unordered dim _ _ hb hc (by omega),
    axisMat_zzz_unordered dim _ _ _ ha hb hc (by omega) (by omega) (by omega)]
  simp only [rotOf_diagonal, Matrix.diagonal_mul_diagonal]
  norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, cczMat, Matrix.smul_apply, smul_eq_mul]
    have hA : (Real.cos (Real.pi / 8) : ℂ) -
        (Real.sin (Real.pi / 8) : ℂ) * Complex.I = phaseC (-(Real.pi / 8)) := by
      rw [phaseC_eq, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hB : (Real.cos (Real.pi / 8) : ℂ) +
        (Real.sin (Real.pi / 8) : ℂ) * Complex.I = phaseC (Real.pi / 8) := by
      rw [phaseC_eq]
    have hNeg : -phaseC (-(Real.pi / 8)) = phaseC (-(Real.pi / 8) + Real.pi) := by
      rw [← phaseC_add, ← neg_one_eq_phaseC_pi]
      ring
    simp only [Real.cos_neg, Real.sin_neg, zsgn]
    by_cases ba : i.val.testBit (off + a.eval env aenv) <;>
      by_cases bb : i.val.testBit (off + b.eval env aenv) <;>
        by_cases bc : i.val.testBit (off + c.eval env aenv) <;>
          simp only [ba, bb, bc, Bool.false_eq_true, Bool.and_true, Bool.and_false,
            ite_true, reduceIte, mul_one, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
            mul_neg, neg_neg] <;>
          simp only [hA, hB, phaseC_add] <;> (try rw [hNeg]) <;> (congr 1; ring)
  · simp [cczMat, hij]

theorem cp_symbolic_denote (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (k a b : GExpr) (ha : off + a.eval env aenv < dim)
    (hb : off + b.eval env aenv < dim) (hab : a.eval env aenv ≠ b.eval env aenv) :
    RotN.denoteSeq dim ((cpRungSym k a b).map (RotSym.eval env aenv off)) =
      phaseC (Real.pi / 2 ^ (k.eval env aenv + 2)) •
        Dictionary.cphaseLSB dim (off + a.eval env aenv) (off + b.eval env aenv)
          (-(Real.pi / 2 ^ (k.eval env aenv))) := by
  simp only [cpRungSym, List.map_cons, List.map_nil, RotN.denoteSeq,
    Matrix.one_mul, RotSym.eval, List.map, PReg.offset, nexpr_eval,
    List.mergeSort_singleton, List.mergeSort_nil, RotN.denote, RotN.theta, RAngleN.val,
    Bool.false_eq_true, ite_false, ite_true, axisMat_zpair_sort]
  rw [axisMat_single_z_diag dim _ ha, axisMat_single_z_diag dim _ hb,
    axisMat_zz_unordered dim _ _ ha hb (by omega)]
  simp only [rotOf_diagonal, Matrix.diagonal_mul_diagonal]
  rw [ExactQFTInPPM.cphaseLSB_phaseC]
  have hA : (Real.cos (Real.pi / 2 ^ (k.eval env aenv + 2)) : ℂ) -
      (Real.sin (Real.pi / 2 ^ (k.eval env aenv + 2)) : ℂ) * Complex.I =
        phaseC (-(Real.pi / 2 ^ (k.eval env aenv + 2))) := by
    rw [phaseC_eq, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hB : (Real.cos (Real.pi / 2 ^ (k.eval env aenv + 2)) : ℂ) +
      (Real.sin (Real.pi / 2 ^ (k.eval env aenv + 2)) : ℂ) * Complex.I =
        phaseC (Real.pi / 2 ^ (k.eval env aenv + 2)) := by rw [phaseC_eq]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      Real.cos_neg, Real.sin_neg, zsgn]
    by_cases ba : i.val.testBit (off + a.eval env aenv) <;>
      by_cases bb : i.val.testBit (off + b.eval env aenv) <;>
        simp only [ba, bb, Bool.false_eq_true, Bool.and_true, Bool.and_false,
          ite_true, reduceIte, mul_one, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
          mul_neg, neg_neg] <;>
        simp only [hA, hB, phaseC_add] <;>
        (congr 1; linarith [ExactQFTInPPM.quarter_angle (k.eval env aenv)])
  · simp [hij]

theorem applyMat_ccx_mul_basis (dim a b t v : Nat)
    (hat : a ≠ t) (hbt : b ≠ t) (ht : t < dim) (hv : v < 2 ^ dim) :
    applyMat dim (.CCX a b t) * basis_vector (2 ^ dim) v =
      basis_vector (2 ^ dim) (if v.testBit a && v.testBit b then v ^^^ 2 ^ t else v) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ v hv i,
    applyMat_CCX dim a b t hat hbt ht]
  rfl

theorem ccx_matrix_dictionary (dim a b t : Nat)
    (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    uc_eval (BaseUCom.CCX a b t : BaseUCom dim) =
      Dictionary.revPerm dim * applyMat dim (.CCX a b t) * Dictionary.revPerm dim := by
  apply FormalRV.Framework.matrix_eq_of_f_to_vec
  intro f
  have hv := funbool_to_nat_lt dim f
  have hw := bitReverseVal_lt dim (funbool_to_nat dim f)
  have hx : bitReverseVal dim (funbool_to_nat dim f) ^^^ 2 ^ t < 2 ^ dim :=
    Nat.xor_lt_two_pow hw (Nat.pow_lt_pow_right (by norm_num) ht)
  rw [f_to_vec_CCX_proved dim a b t ha hb ht hab hat hbt,
    Matrix.mul_assoc, Matrix.mul_assoc]
  change _ = Dictionary.revPerm dim * (applyMat dim (.CCX a b t) *
    (Dictionary.revPerm dim * basis_vector (2 ^ dim) (funbool_to_nat dim f)))
  rw [Dictionary.revPerm_mul_basis dim _ hv,
    applyMat_ccx_mul_basis dim a b t _ hat hbt ht hw,
    Dictionary.bitReverseVal_funbool dim f a ha, Dictionary.bitReverseVal_funbool dim f b hb]
  by_cases habf : f a && f b
  · rw [ite_eq_left habf, Dictionary.revPerm_mul_basis dim _ hx,
      Dictionary.revPerm_flip_funbool dim t ht f (!(f t)) rfl, habf, Bool.xor_true]
    rfl
  · rw [ite_eq_right habf, Dictionary.revPerm_mul_basis dim _ hw,
      bitReverseVal_involutive dim _ hv, Bool.eq_false_iff.mpr habf,
      Bool.xor_false, FormalRV.Framework.update_self]
    rfl

theorem ccx_symbolic_denote (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b t : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (ht : off + t.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hat : a.eval env aenv ≠ t.eval env aenv)
    (hbt : b.eval env aenv ≠ t.eval env aenv) :
    RotN.denoteSeq dim ((gateRotsSym (.CCX a b t)).map (RotSym.eval env aenv off)) =
      (-(phaseC (-(Real.pi / 8)))) • applyMat dim
        (.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + t.eval env aenv)) := by
  simp only [gateRotsSym, List.map_append, RotN.denoteSeq_append]
  rw [h_symbolic_ground, ExactQFTInPPM.denoteSeq_hRots dim _ ht,
    ccz_symbolic_denote dim env aenv off a b t ha hb ht hab hat hbt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Matrix.mul_assoc]
  unfold hadSum cczMat
  rw [had_conj_core dim _ _ _ (by omega) (by omega) ht, smul_smul]
  congr 1
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 from by rw [sq]; exact hs2]
  ring

#verify_clean FormalRV.QParamSpecPPM.GateDictionary.x_matrix_dictionary
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ccz_symbolic_denote
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.cp_symbolic_denote
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ccx_matrix_dictionary
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.ccx_symbolic_denote

end FormalRV.QParamSpecPPM.GateDictionary