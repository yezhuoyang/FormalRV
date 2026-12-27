import FormalRV.Compile.Code.SignedPauliMatrix

/-!
# The quantum X/Z commutation table of the declared logicals

This module derives the complete quantum X/Z commutation table from the declaration checker, for the
written mixed, signed representatives and with no encoding premise. The logical operators `X` and `Z` are
involutions (`x_involution`, `z_involution`); `xz_same` and `xz_distinct` give anticommutation at the same
index and commutation at distinct indices, `xx_commutes` and `zz_commutes` the commutation within an axis,
and `x_parent` / `z_parent` relate them to the selected parent words.
-/

namespace FormalRV.Compile.DeclaredLogicalMatrices

open FormalRV.QParamQEC.Syntax FormalRV.Framework.PauliSem FormalRV.PauliRotation
open CodeInterpretation SignedPauliMatrix

theorem signed_anticommutes (n : Nat) (p q : PauliString)
    (hp : p.ops.length = n) (hq : q.ops.length = n) (h : p.commutes q = false) :
    signedMatrix n p * signedMatrix n q = -(signedMatrix n q * signedMatrix n p) := by
  have hcount : (List.range n).countP (fun i ↦
      pauliAC (pauliBQ (pauliAt p i)) (pauliBQ (pauliAt q i))) =
      (p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2) := by
    rw [zip_eq_range n p q hp hq]
    simp only [List.countP_map, pauliBQ_anticommutes, Function.comp_def]
  have hodd : Odd ((p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2)) := by
    rw [← Nat.not_even_iff_odd, Nat.even_iff]
    simpa [PauliString.commutes] using! h
  have hm := opsMat_mul_sign n (fun i ↦ pauliBQ (pauliAt p i))
    (fun i ↦ pauliBQ (pauliAt q i))
  rw [hcount, Odd.neg_one_pow hodd, neg_one_smul] at hm
  simp only [signedMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm, smul_neg]
  rw [mul_comm (phaseScalar p.phase) (phaseScalar q.phase)]

def xWord (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) : PauliString := by
  have hi : i.val < code.logX.length := by have := (checkCode_basis code hc).1; omega
  exact denseOper code.n code.logX[i.val]

def zWord (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) : PauliString := by
  have hi : i.val < code.logZ.length := by have := (checkCode_basis code hc).2.1; omega
  exact denseOper code.n code.logZ[i.val]

theorem selected_x (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    selectedLogical code .x i.val = some (xWord code hc i) := by
  obtain ⟨c, _, _, hl⟩ := checkCode_sound code hc
  have hi : i.val < code.logX.length := by have := (checkCode_basis code hc).1; omega
  have h := hl i.val i.isLt .x
  simp only [logicalValid, selectedLogical, i.isLt, ite_true, basisOper, List.getElem?_eq_getElem hi,
    Option.bind_some] at h ⊢
  cases hv : supportValid code.n code.logX[i.val] <;>
    simp [signedCodeOper, hv, xWord] at h ⊢

theorem selected_z (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    selectedLogical code .z i.val = some (zWord code hc i) := by
  obtain ⟨c, _, _, hl⟩ := checkCode_sound code hc
  have hi : i.val < code.logZ.length := by have := (checkCode_basis code hc).2.1; omega
  have h := hl i.val i.isLt .z
  simp only [logicalValid, selectedLogical, i.isLt, ite_true, basisOper] at h ⊢
  cases hv : supportValid code.n code.logZ[i.val] <;>
    simp [signedCodeOper, hv, zWord, hi] at h ⊢

noncomputable def X (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :=
  signedMatrix code.n (xWord code hc i)

noncomputable def Z (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :=
  signedMatrix code.n (zWord code hc i)

theorem x_involution (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    X code hc i * X code hc i = 1 :=
  signedMatrix_involution _ _ (denseOper_real _ _)

theorem z_involution (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    Z code hc i * Z code hc i = 1 :=
  signedMatrix_involution _ _ (denseOper_real _ _)

theorem xz_same (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    X code hc i * Z code hc i = -(Z code hc i * X code hc i) := by
  have ht := checked_symplectic code hc i.val i.val i.isLt i.isLt _ _ _ _
    (selected_x code hc i) (selected_z code hc i)
    (selected_x code hc i) (selected_z code hc i)
  exact signed_anticommutes code.n _ _ (by simp [xWord, denseOper])
    (by simp [zWord, denseOper]) (by simpa using! ht.2.2.1)

theorem xz_distinct (code : CodeBlock) (hc : checkCode code = true)
    (i j : Fin code.k) (hij : i ≠ j) : X code hc i * Z code hc j = Z code hc j * X code hc i := by
  have ht := checked_symplectic code hc i.val j.val i.isLt j.isLt _ _ _ _
    (selected_x code hc i) (selected_z code hc i)
    (selected_x code hc j) (selected_z code hc j)
  exact signedMatrix_commutes code.n _ _ (by simp [xWord, denseOper])
    (by simp [zWord, denseOper]) (by simpa [Fin.val_inj, hij] using! ht.2.2.1)

theorem xx_commutes (code : CodeBlock) (hc : checkCode code = true) (i j : Fin code.k) :
    X code hc i * X code hc j = X code hc j * X code hc i := by
  have ht := checked_symplectic code hc i.val j.val i.isLt j.isLt _ _ _ _
    (selected_x code hc i) (selected_z code hc i)
    (selected_x code hc j) (selected_z code hc j)
  exact signedMatrix_commutes code.n _ _ (by simp [xWord, denseOper])
    (by simp [xWord, denseOper]) ht.1

theorem zz_commutes (code : CodeBlock) (hc : checkCode code = true) (i j : Fin code.k) :
    Z code hc i * Z code hc j = Z code hc j * Z code hc i := by
  have ht := checked_symplectic code hc i.val j.val i.isLt j.isLt _ _ _ _
    (selected_x code hc i) (selected_z code hc i)
    (selected_x code hc j) (selected_z code hc j)
  exact signedMatrix_commutes code.n _ _ (by simp [zWord, denseOper])
    (by simp [zWord, denseOper]) ht.2.1

theorem x_parent (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) (op : CodeOper) (ho : op ∈ code.stabs) :
    X code hc i * signedMatrix code.n (denseOper code.n op) =
      signedMatrix code.n (denseOper code.n op) * X code hc i := by
  obtain ⟨c, hi, _, _⟩ := checkCode_sound code hc
  apply (checked_logical_quantum code hc c hi .x i.val i.isLt _
    (selected_x code hc i)).2.2
  rw [interpreted_checks code c hi]
  exact List.mem_map.mpr ⟨op, ho, rfl⟩

theorem z_parent (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) (op : CodeOper) (ho : op ∈ code.stabs) :
    Z code hc i * signedMatrix code.n (denseOper code.n op) =
      signedMatrix code.n (denseOper code.n op) * Z code hc i := by
  obtain ⟨c, hi, _, _⟩ := checkCode_sound code hc
  apply (checked_logical_quantum code hc c hi .z i.val i.isLt _
    (selected_z code hc i)).2.2
  rw [interpreted_checks code c hi]
  exact List.mem_map.mpr ⟨op, ho, rfl⟩

#verify_clean signed_anticommutes
#verify_clean selected_x
#verify_clean selected_z
#verify_clean x_involution
#verify_clean z_involution
#verify_clean xz_same
#verify_clean xz_distinct
#verify_clean xx_commutes
#verify_clean zz_commutes
#verify_clean x_parent
#verify_clean z_parent

end FormalRV.Compile.DeclaredLogicalMatrices
