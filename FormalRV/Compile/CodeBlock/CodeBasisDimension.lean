import FormalRV.Compile.Code.PauliBinaryDual
import FormalRV.Compile.CodeBlock.LogicalProjectorExistence
import FormalRV.Compile.CodeBlock.BlockEncodingDimension
import Mathlib.LinearAlgebra.Trace

/-!
# Quantum dimension of a checked independent stabilizer basis

This module computes the quantum dimension of an independent stabilizer basis selected by a checked
binary rank witness. Binary dual coordinates supply actual Pauli commutation duals (`dualMatrix`,
`parent_comm`), the basis projector is a projector (`projector_isProj`), and `basis_dimension` shows
its range `space` has dimension exactly `2 ^ code.k` when `rank + k = n`.
-/

namespace FormalRV.Compile.CodeBasisDimension

open FormalRV.QParamQEC.Syntax CodeInterpretation CodeRankCertificate SignedPauliMatrix
open EncodingCompleteness SignedCodespaceExistence LogicalProjectorExistence
open scoped Matrix BigOperators

variable {code : CodeBlock}

def basisOper (w : Witness code) (i : Fin w.rank) : CodeOper :=
  code.stabs[(w.basisIndex i).val]

def basisOps (w : Witness code) := List.ofFn (basisOper w)

noncomputable def basisMatrix (w : Witness code) (i : Fin w.rank) :=
  signedMatrix code.n (denseOper code.n (basisOper w i))

noncomputable def dualMatrix (w : Witness code) (i : Fin w.rank) :=
  signedMatrix code.n (PauliBinaryDual.word (w.dual i))

noncomputable def space (w : Witness code) :=
  BlockEncoding.codespace ((basisOps w).map (fun op ↦ signedMatrix code.n (denseOper code.n op)))

noncomputable def projector (n : Nat) (ops : List CodeOper) :=
  ((2 : ℂ) ^ ops.length)⁻¹ • projectorSum n ops

theorem basis_mem (w : Witness code) (op : CodeOper) (ho : op ∈ basisOps w) : op ∈ code.stabs := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
  exact List.getElem_mem (w.basisIndex i).isLt

private theorem parent_comm (code : CodeBlock) (hc : checkCode code = true)
    (op p : CodeOper) (ho : op ∈ code.stabs) (hp : p ∈ code.stabs) :
    signedMatrix code.n (denseOper code.n op) * signedMatrix code.n (denseOper code.n p) =
      signedMatrix code.n (denseOper code.n p) * signedMatrix code.n (denseOper code.n op) := by
  obtain ⟨c, hi, _, _⟩ := checkCode_sound code hc
  have hm : ∀ q ∈ code.stabs, denseOper code.n q ∈ c.checks := by
    intro q hq
    rw [interpreted_checks code c hi]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact (checked_parents_quantum code hc c hi _ (hm op ho)).2.2 _ (hm p hp)

theorem basis_trace (w : Witness code) (hw : w.Valid) :
    Matrix.trace (projectorSum code.n (basisOps w)) = (2 : ℂ) ^ code.n := by
  have hd : ∀ i, dualMatrix w i * dualMatrix w i = 1 := fun i ↦
    signedMatrix_involution code.n _ (Or.inl rfl)
  have ha : ∀ i, dualMatrix w i * basisMatrix w i = -(basisMatrix w i * dualMatrix w i) := by
    intro i
    apply DeclaredLogicalMatrices.signed_anticommutes code.n _ _
      (PauliBinaryDual.word_width _) (by simp [denseOper])
    apply Bool.eq_false_iff.mpr
    intro hy
    have hz := (PauliBinaryDual.commutes_iff (w.dual i) (basisOper w i)).mp hy
    change dot (w.dual i) (w.basis i) = 0 at hz
    simp [hw.1] at hz
  have ho : ∀ i j, i ≠ j → dualMatrix w i * basisMatrix w j = basisMatrix w j * dualMatrix w i := by
    intro i j hij
    apply signedMatrix_commutes code.n _ _
      (PauliBinaryDual.word_width _) (by simp [denseOper])
    apply (PauliBinaryDual.commutes_iff _ _).mpr
    change dot (w.dual i) (w.basis j) = 0
    simp [hw.1, hij]
  have ht := trace_factors_with_duals (basisMatrix w) (dualMatrix w) hd ha ho
  simpa only [projector_eq_prod, basisOps, List.map_ofFn, List.ofFn_eq_map,
    List.map_map, Function.comp_def, basisMatrix, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] using ht

theorem projector_isProj (code : CodeBlock) (hc : checkCode code = true) (w : Witness code) :
    LinearMap.IsProj (space w) (projector code.n (basisOps w)).toLin' := by
  constructor
  · intro v S hS
    obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hS
    have hf := projector_left_fixed code.n (basisOps w)
      (signedMatrix code.n (denseOper code.n op))
      (signedMatrix_involution _ _ (denseOper_real _ _)) ⟨op, ho, rfl⟩
      (fun p hp ↦ parent_comm code hc op p (basis_mem w op ho) (basis_mem w p hp))
    change signedMatrix code.n (denseOper code.n op) *ᵥ
      (projector code.n (basisOps w) *ᵥ v) = projector code.n (basisOps w) *ᵥ v
    rw [Matrix.mulVec_mulVec, projector, Matrix.mul_smul, hf]
  · intro v hv
    have hf : ∀ op ∈ basisOps w, signedMatrix code.n (denseOper code.n op) *ᵥ v = v := by
      intro op ho
      exact hv _ (List.mem_map.mpr ⟨op, ho, rfl⟩)
    change projector code.n (basisOps w) *ᵥ v = v
    rw [projector, Matrix.smul_mulVec, projectorSum_fixed _ _ _ hf, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]

/-- The independent basis has exactly the expected Hilbert-space dimension. -/
theorem basis_dimension (code : CodeBlock) (hc : checkCode code = true)
    (w : Witness code) (hw : w.Valid) (hr : w.rank + code.k = code.n) :
    Module.finrank ℂ (space w) = 2 ^ code.k := by
  have ht := (Matrix.trace_mulVecLin_eq _).symm.trans (projector_isProj code hc w).trace
  rw [projector, Matrix.trace_smul, basis_trace w hw] at ht
  have hl : (basisOps w).length = w.rank := by simp [basisOps]
  have hpow : (2 : ℂ) ^ code.n = (2 : ℂ) ^ w.rank * 2 ^ code.k := by rw [← hr, pow_add]
  rw [hl, hpow] at ht
  have hn : (2 : ℂ) ^ w.rank ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : ((Module.finrank ℂ (space w) : Nat) : ℂ) = (2 : ℂ) ^ code.k := by
    rw [← ht]
    change ((2 : ℂ) ^ w.rank)⁻¹ * ((2 : ℂ) ^ w.rank * 2 ^ code.k) = _
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  exact_mod_cast he

#verify_clean basis_mem
#verify_clean basis_trace
#verify_clean projector_isProj
#verify_clean basis_dimension

end FormalRV.Compile.CodeBasisDimension
