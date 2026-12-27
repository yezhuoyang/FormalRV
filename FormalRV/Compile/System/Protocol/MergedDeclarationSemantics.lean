import FormalRV.Compile.Validation.ReachableMergeSigns
import FormalRV.Compile.System.Protocol.SystemTensorEmbedding
import FormalRV.Compile.Code.PauliWordMatrix

/-!
# Signed merged declarations in the ideal merge basis

This module interprets the actual signed merged declarations in the same basis as the ideal merge
instrument (`flatten`). Appended ancillas and decoded signs are derived from the declared Pauli strings
(`append_matrix`, `outcome_matrix`). `declared_checks` and `declared_checks_fixed` show that every
outcome-signed declared generator fixes the flattened ideal merge branch, and
`declared_bad_dependency_zero` shows that a dependency among the signed checks with a nontrivial scalar
forces the branch to zero, rather than removing that outcome from the semantics.
-/

namespace FormalRV.Compile.MergedDeclarationSemantics

open Matrix FormalRV.Framework.PauliSem FormalRV.PauliRotation
open SignedPauliMatrix CanonicalStabilizer SystemTensorEmbedding SystemTensorPermutation
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker BigOperators

noncomputable def flatten (n : Nat) := Matrix.reindexAlgEquiv ℂ ℂ (paddingIndex n 1)

private theorem tensor_ops (n k : Nat) (f g h : Nat → FormalRV.BQCode.Pauli)
    (hl : ∀ i : Fin n, h i.val = f i.val)
    (hr : ∀ i : Fin k, h (n + i.val) = g i.val) :
    Matrix.reindexAlgEquiv ℂ ℂ (paddingIndex n k) (opsMat n f ⊗ₖ opsMat k g) =
      opsMat (n + k) h := by
  ext row col
  obtain ⟨⟨i, a⟩, rfl⟩ := (paddingIndex n k).surjective row
  obtain ⟨⟨j, b⟩, rfl⟩ := (paddingIndex n k).surjective col
  obtain ⟨i, rfl⟩ := finFunctionFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finFunctionFinEquiv.surjective j
  obtain ⟨a, rfl⟩ := finFunctionFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective b
  simp only [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kronecker_apply]
  rw [← encode_append, ← encode_append, opsMat_basis_product,
    opsMat_basis_product, opsMat_basis_product, Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right, hl, hr]

private theorem single_ops (a : Pauli) :
    opsMat 1 (fun _ ↦ pauliBQ a) = (pauliBQ a).toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;>
    simp [opsMat, pauliBQ, FormalRV.BQCode.Pauli.toMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv,
      Fin.divNat, Fin.modNat]

theorem append_matrix (p : PauliString) (a : Pauli) (hp : p.ops.length = n) :
    signedMatrix (n + 1) (appendAncilla p a) =
      flatten n (signedMatrix n p ⊗ₖ (pauliBQ a).toMatrix) := by
  have ht := tensor_ops n 1 (fun i ↦ pauliBQ (pauliAt p i)) (fun _ ↦ pauliBQ a)
    (fun i ↦ pauliBQ (pauliAt (appendAncilla p a) i))
    (fun i ↦ by
      have hi : i.val < p.ops.length := by omega
      simp [pauliAt, appendAncilla, List.getElem?_append_left hi])
    (fun i ↦ by
      have hi : i.val = 0 := by omega
      simp [pauliAt, appendAncilla, ← hp])
  rw [single_ops] at ht
  simp only [signedMatrix, appendAncilla, Matrix.smul_kronecker, flatten, map_smul, ht]

theorem outcome_matrix (p : PauliString) (b : Bool) :
    signedMatrix n (outcomeSign p b) = sgn b • signedMatrix n p := by
  have h : phaseScalar (outcomeSign p b).phase = sgn b * phaseScalar p.phase := by
    cases b <;> cases hphase : p.phase <;>
      simp [outcomeSign, hphase, Phase.neg, phaseScalar, sgn]
  simp only [signedMatrix, smul_smul, h]
  rfl

private theorem ancilla_I : (pauliBQ Pauli.I).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliBQ, FormalRV.BQCode.Pauli.toMatrix]

private theorem ancilla_X : (pauliBQ Pauli.X).toMatrix = X1 := rfl

theorem declared_checks (c : FormalRV.QEC.StabilizerCode) (p : PauliString)
    (hc : ∀ S ∈ c.checks, S.ops.length = c.n) (hp : p.ops.length = c.n)
    (connection bare : Bool) :
    (mergedOutcome c p connection bare).checks.map (signedMatrix (c.n + 1)) =
      (ReachableMergeSigns.checks (c.checks.map (signedMatrix c.n))
        (signedMatrix c.n p) connection bare).map (flatten c.n) := by
  have hparents : (c.checks.map (fun S ↦ appendAncilla S .I)).map
      (signedMatrix (c.n + 1)) =
      (c.checks.map (fun S ↦ signedMatrix c.n S ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ))).map (flatten c.n) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro S hS
    simp only [Function.comp_apply, append_matrix S .I (hc S hS), ancilla_I]
  simp only [mergedOutcome, List.map_append, List.map_cons, List.map_nil,
    outcome_matrix, append_matrix p .X hp,
    append_matrix (n := c.n) (PauliString.identity c.n) .X (by simp [PauliString.identity]),
    ancilla_X, PauliWordMatrix.signedMatrix_identity, hparents,
    ReachableMergeSigns.checks, List.map_map, Function.comp_def, map_smul]

/-- Every actual outcome-signed declared generator fixes the same flattened ideal merge branch. -/
theorem declared_checks_fixed (c : FormalRV.QEC.StabilizerCode) (p : PauliString)
    (hc : ∀ S ∈ c.checks, S.ops.length = c.n) (hp : p.ops.length = c.n)
    (ρ : Matrix (Fin (2 ^ c.n)) (Fin (2 ^ c.n)) ℂ)
    (hinv : signedMatrix c.n p * signedMatrix c.n p = 1)
    (hstate : ∀ S ∈ c.checks,
      signedMatrix c.n S * ρ = ρ ∧ ρ * signedMatrix c.n S = ρ ∧
        signedMatrix c.n S * signedMatrix c.n p = signedMatrix c.n p * signedMatrix c.n S)
    (connection bare : Bool) (S : PauliString)
    (hS : S ∈ (mergedOutcome c p connection bare).checks) :
    signedMatrix (c.n + 1) S *
        flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) =
      flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) := by
  have hs : signedMatrix (c.n + 1) S ∈
      (mergedOutcome c p connection bare).checks.map (signedMatrix (c.n + 1)) :=
    List.mem_map.mpr ⟨S, hS, rfl⟩
  rw [declared_checks c p hc hp connection bare] at hs
  obtain ⟨T, hT, he⟩ := List.mem_map.mp hs
  rw [← he, ← map_mul]
  refine congrArg (flatten c.n) ?_
  apply ReachableMergeSigns.checks_fixed _ _ ρ hinv _ connection bare T hT
  intro U hU
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hU
  exact hstate Q hQ

/-- A dependency among the declared signed checks with a nontrivial scalar forces the actual
branch to zero, rather than removing that outcome from the semantics. -/
theorem declared_bad_dependency_zero (c : FormalRV.QEC.StabilizerCode) (p : PauliString)
    (hc : ∀ S ∈ c.checks, S.ops.length = c.n) (hp : p.ops.length = c.n)
    (ρ : Matrix (Fin (2 ^ c.n)) (Fin (2 ^ c.n)) ℂ)
    (hinv : signedMatrix c.n p * signedMatrix c.n p = 1)
    (hstate : ∀ S ∈ c.checks,
      signedMatrix c.n S * ρ = ρ ∧ ρ * signedMatrix c.n S = ρ ∧
        signedMatrix c.n S * signedMatrix c.n p = signedMatrix c.n p * signedMatrix c.n S)
    (connection bare : Bool) (selected : List PauliString)
    (hs : ∀ S ∈ selected, S ∈ (mergedOutcome c p connection bare).checks)
    (phase : ℂ) (hne : phase ≠ 1)
    (hphase : (selected.map (signedMatrix (c.n + 1))).prod = phase • 1) :
    flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) = 0 := by
  have hfixed : (selected.map (signedMatrix (c.n + 1))).prod *
      flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) =
        flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) := by
    clear hphase
    induction selected with
    | nil => simp
    | cons S rest ih =>
        rw [List.map_cons, List.prod_cons, Matrix.mul_assoc,
          ih (fun T hT ↦ hs T (List.mem_cons_of_mem S hT)),
          declared_checks_fixed c p hc hp ρ hinv hstate connection bare S
            (hs S List.mem_cons_self)]
  rw [hphase, Matrix.smul_mul, Matrix.one_mul] at hfixed
  ext i j
  have h := congrFun (congrFun hfixed i) j
  change phase * _ = _ at h
  exact (mul_eq_zero.mp (show (phase - 1) *
    flatten c.n (mergeBranch (signedMatrix c.n p) ρ connection bare) i j = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

#verify_clean append_matrix
#verify_clean outcome_matrix
#verify_clean declared_checks
#verify_clean declared_checks_fixed
#verify_clean declared_bad_dependency_zero

end FormalRV.Compile.MergedDeclarationSemantics
