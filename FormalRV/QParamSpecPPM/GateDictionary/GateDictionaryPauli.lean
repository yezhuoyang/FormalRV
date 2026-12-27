import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryMatrices
import FormalRV.Verifier.ProofGate

/-!
# The Pauli dictionary for arbitrary distinct axes

Sparse rotation axes use little-endian matrices, whereas the actual padded gate matrices use
big-endian matrices. The same bit-reversal dictionary works for every valid factor list,
including unsorted lists and Y factors with their exact complex phase.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GateDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Descent FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open Matrix

theorem axisMat_cons_distinct (dim : Nat) (f : PFactor) (P : PauliProduct)
    (hd : f.qubit ∉ P.map PFactor.qubit) :
    axisMat dim (f :: P) = axisMat dim [f] * axisMat dim P := by
  unfold axisMat
  rw [opsMat_mul_pointwise dim _ _ (fun k ↦ by
    by_cases hf : f.qubit = k
    · right
      subst k
      unfold kindFn
      rw [List.find?_eq_none.mpr (fun g hg ↦ by
        simp only [beq_iff_eq]
        exact fun he ↦ hd (List.mem_map.mpr ⟨g, hg, he⟩))]
    · left
      rw [kindFn_single, ite_eq_right hf])]
  congr 1
  funext i
  rw [mulP, kindFn_single]
  by_cases hf : f.qubit = i
  · rw [ite_eq_left hf, ite_eq_right (pkindToBQ_ne_I _)]
    simp [kindFn, hf]
  · rw [ite_eq_right hf, ite_eq_left rfl]
    simp [kindFn, hf]

theorem kindFn_of_mem_distinct (P : PauliProduct) (f : PFactor)
    (hd : (P.map PFactor.qubit).Nodup) (hf : f ∈ P) :
    kindFn P f.qubit = pkindToBQ f.kind := by
  induction P with
  | nil => simp at hf
  | cons g P ih =>
    obtain ⟨hg, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hf with rfl | hf
    · exact kindFn_cons_self f P
    · have hgf : g.qubit ≠ f.qubit := fun he ↦
        hg (he ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)
      rw [kindFn_cons_ne g P f.qubit hgf, ih ht hf]

theorem kindFn_perm_distinct {P Q : PauliProduct} (hp : P.Perm Q)
    (hd : (P.map PFactor.qubit).Nodup) : kindFn P = kindFn Q := by
  funext i
  cases he : P.find? (fun f ↦ f.qubit == i) with
  | none =>
    have hnone : Q.find? (fun f ↦ f.qubit == i) = none :=
      List.find?_eq_none.mpr (fun f hf ↦
        List.find?_eq_none.mp he f (hp.mem_iff.mpr hf))
    simp [kindFn, he, hnone]
  | some f =>
    have hf : f ∈ P := List.mem_of_find?_eq_some he
    have hfi : f.qubit = i := by simpa using! List.find?_some he
    rw [← hfi, kindFn_of_mem_distinct P f hd hf,
      kindFn_of_mem_distinct Q f ((hp.map _).nodup_iff.mp hd) (hp.mem_iff.mp hf)]

theorem axisMat_perm_distinct (dim : Nat) {P Q : PauliProduct} (hp : P.Perm Q)
    (hd : (P.map PFactor.qubit).Nodup) : axisMat dim P = axisMat dim Q := by
  simp only [axisMat, kindFn_perm_distinct hp hd]

theorem axisMat_sort_distinct (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) :
    axisMat dim (P.mergeSort (fun a b ↦ decide (a.qubit ≤ b.qubit))) =
      axisMat dim P := by
  exact (axisMat_perm_distinct dim (List.mergeSort_perm P _).symm hd).symm

theorem z_matrix_dictionary (dim q : Nat) (hq : q < dim) :
    Dictionary.revPerm dim * axisMat dim [⟨q, .z⟩] * Dictionary.revPerm dim =
      pad_u dim q σz := by
  have hz : σz = proj0 - proj1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σz, proj0, proj1]
  apply FormalRV.Framework.matrix_eq_of_f_to_vec
  intro f
  have hv := funbool_to_nat_lt dim f
  have hw := bitReverseVal_lt dim (funbool_to_nat dim f)
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change Dictionary.revPerm dim * (axisMat dim [⟨q, .z⟩] *
    (Dictionary.revPerm dim * basis_vector (2 ^ dim) (funbool_to_nat dim f))) = _
  rw [Dictionary.revPerm_mul_basis dim _ hv, Dictionary.axisMat_z_mul_basis dim q _ hq hw,
    Matrix.mul_smul, Dictionary.revPerm_mul_basis dim _ hw,
    bitReverseVal_involutive dim _ hv, Dictionary.bitReverseVal_funbool dim f q hq,
    hz, pad_u_sub, Matrix.sub_mul, pad_u_proj0_on_f_to_vec dim q hq f,
    pad_u_proj1_on_f_to_vec dim q hq f]
  cases f q <;> simp [f_to_vec]

theorem y_axis_exact_phase (dim q : Nat) (hq : q < dim) :
    axisMat dim [⟨q, .y⟩] =
      Complex.I • (axisMat dim [⟨q, .x⟩] * axisMat dim [⟨q, .z⟩]) := by
  rw [axisMat_single_z_diag dim q hq]
  ext i j
  rw [axisMat_single_y_apply dim q hq, Matrix.smul_apply, Matrix.mul_diagonal,
    axisMat_single_x_apply dim q hq]
  by_cases h : i.val = j.val ^^^ 2 ^ q
  · simp only [h, ite_true, one_mul, smul_eq_mul]
    split_ifs <;> simp
  · simp [h]

theorem y_matrix_dictionary (dim q : Nat) (hq : q < dim) :
    Dictionary.revPerm dim * axisMat dim [⟨q, .y⟩] * Dictionary.revPerm dim =
      pad_u dim q σy := by
  rw [y_axis_exact_phase dim q hq, Matrix.mul_smul, Matrix.smul_mul,
    ← Dictionary.revPerm_conj_mul, x_matrix_dictionary dim q hq,
    z_matrix_dictionary dim q hq]
  change Complex.I • (pad_u dim q (rotation Real.pi 0 Real.pi) * pad_u dim q σz) = _
  rw [rotation_X, pad_u_mul_pad_u, ← pad_u_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz]

/-- The actual single-qubit Pauli matrix, before padding to its data wire. -/
noncomputable def pauliMatrix : PKind → Matrix (Fin 2) (Fin 2) ℂ
  | .x => σx
  | .y => σy
  | .z => σz

theorem pauli_factor_dictionary (dim : Nat) (f : PFactor) (hf : f.qubit < dim) :
    Dictionary.revPerm dim * axisMat dim [f] * Dictionary.revPerm dim =
      pad_u dim f.qubit (pauliMatrix f.kind) := by
  rcases f with ⟨q, k⟩
  cases k with
  | x =>
    rw [x_matrix_dictionary dim q hf]
    change pad_u dim q (rotation Real.pi 0 Real.pi) = _
    rw [rotation_X]
    rfl
  | y => exact y_matrix_dictionary dim q hf
  | z => exact z_matrix_dictionary dim q hf

/-- Every distinct valid Pauli axis denotes the product of the actual padded Pauli matrices. -/
theorem pauli_product_dictionary (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim) :
    Dictionary.revPerm dim * axisMat dim P * Dictionary.revPerm dim =
      (P.map (fun f ↦ pad_u dim f.qubit (pauliMatrix f.kind))).prod := by
  induction P with
  | nil =>
    change Dictionary.revPerm dim * opsMat dim (fun _ ↦ FormalRV.BQCode.Pauli.I) *
      Dictionary.revPerm dim = 1
    rw [opsMat_one, Matrix.mul_one, Dictionary.revPerm_mul_self]
  | cons f P ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hd
    rw [axisMat_cons_distinct dim f P hf, ← Dictionary.revPerm_conj_mul,
      pauli_factor_dictionary dim f (hw f List.mem_cons_self),
      ih ht (fun g hg ↦ hw g (List.mem_cons_of_mem f hg))]
    rfl

/-- The reverse factor order is the one used by the emitted sequential frame program. -/
theorem pauli_product_reverse_dictionary (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim) :
    Dictionary.revPerm dim * axisMat dim P * Dictionary.revPerm dim =
      ((P.map (fun f ↦ pad_u dim f.qubit (pauliMatrix f.kind))).reverse).prod := by
  have hp : P.Perm P.reverse := (List.reverse_perm P).symm
  rw [axisMat_perm_distinct dim hp hd,
    pauli_product_dictionary dim P.reverse ((hp.map _).nodup_iff.mp hd)
      (fun f hf ↦ hw f (hp.mem_iff.mpr hf))]
  simp only [List.map_reverse]

/-- Canonicalizing a distinct symbolic axis preserves its actual padded Pauli operator. -/
theorem rotSym_axis_dictionary (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (r : RotSym)
    (hd : (r.axis.map (fun f ↦ f.reg.offset off + f.qubit.eval env aenv)).Nodup)
    (hw : ∀ f ∈ r.axis, f.reg.offset off + f.qubit.eval env aenv < dim) :
    Dictionary.revPerm dim * axisMat dim (r.eval env aenv off).axis *
        Dictionary.revPerm dim =
      (r.axis.map (fun f ↦ pad_u dim (f.reg.offset off + f.qubit.eval env aenv)
        (pauliMatrix f.kind))).prod := by
  let P : PauliProduct := r.axis.map (fun f ↦
    ⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩)
  have hP : (P.map PFactor.qubit).Nodup := by simpa [P, List.map_map] using! hd
  have hW : ∀ f ∈ P, f.qubit < dim := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hw g hg
  change Dictionary.revPerm dim *
    axisMat dim (P.mergeSort (fun a b ↦ decide (a.qubit ≤ b.qubit))) *
      Dictionary.revPerm dim = _
  rw [axisMat_sort_distinct dim P hP, pauli_product_dictionary dim P hP hW]
  simp only [P, List.map_map, Function.comp_def]

end FormalRV.QParamSpecPPM.GateDictionary

#verify_clean FormalRV.QParamSpecPPM.GateDictionary.axisMat_sort_distinct
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.y_matrix_dictionary
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.pauli_product_dictionary
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.pauli_product_reverse_dictionary
#verify_clean FormalRV.QParamSpecPPM.GateDictionary.rotSym_axis_dictionary
