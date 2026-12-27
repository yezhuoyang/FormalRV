import FormalRV.Compile.Code.SignedPauliMatrix
import FormalRV.PPM.Rules.PPMUpdateInvariants

/-!
# Signed Pauli string multiplication agrees with tensor matrices

This module shows that multiplication of the authoritative signed Pauli strings agrees with their tensor
matrix interpretation (`signedMatrix_mul`, `tensor_mul`, `pauliMatrix_mul`). Local overlaps retain all four
phases, including imaginary intermediate products (`phaseScalar_mul`). The word rules distinguish ordinary
product order (`signedMatrix_product`) from chronological application order, where each new operation
multiplies on the left (`signedMatrix_chronological`, `signedMatrix_chronological_word`). All factors must
have the same declared width.
-/

namespace FormalRV.Compile.PauliWordMatrix

open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMUpdate
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.PauliRotation

/-- The four-phase multiplication table is interpreted by ordinary complex multiplication. -/
theorem phaseScalar_mul (p q : Phase) :
    phaseScalar (p.mul q) = phaseScalar p * phaseScalar q := by
  cases p <;> cases q <;> simp [Phase.mul, phaseScalar]

/-- The signed single-qubit multiplication table agrees with the existing Pauli matrices. -/
theorem pauliMatrix_mul (p q : Pauli) :
    (pauliBQ p).toMatrix * (pauliBQ q).toMatrix =
      phaseScalar (p.mul q).1 • (pauliBQ (p.mul q).2).toMatrix := by
  cases p <;> cases q <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mul, pauliBQ, phaseScalar, FormalRV.BQCode.Pauli.toMatrix,
        Matrix.mul_apply, Fin.sum_univ_two])

private theorem fold_phase_scalar (pairs : List (Pauli × Pauli))
    (phase : Phase) (ops : List Pauli) :
    phaseScalar ((pairs.foldl (fun (acc : Phase × List Pauli) (ab : Pauli × Pauli) ↦
      (acc.1.mul (ab.1.mul ab.2).1, acc.2 ++ [(ab.1.mul ab.2).2])) (phase, ops)).1) =
      phaseScalar phase * (pairs.map (fun ab ↦ phaseScalar (ab.1.mul ab.2).1)).prod := by
  induction pairs generalizing phase ops with
  | nil => simp
  | cons pair pairs ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, phaseScalar_mul]
      exact mul_assoc _ _ _

/-- The global phase includes both input phases and every local overlap phase. -/
theorem mul_phase_scalar (p q : PauliString) :
    phaseScalar (p.mul q).phase = (phaseScalar p.phase * phaseScalar q.phase) *
      ((p.ops.zip q.ops).map (fun ab ↦ phaseScalar (ab.1.mul ab.2).1)).prod := by
  simp only [PauliString.mul]
  rw [phaseScalar_mul, phaseScalar_mul, fold_phase_scalar]
  simp only [phaseScalar, one_mul]

private noncomputable abbrev tensor (n : Nat) (ops : List Pauli) :=
  opsMat n (fun i ↦ pauliBQ ((ops[i]?).getD .I))

private theorem tensor_cons (n : Nat) (p : Pauli) (ps : List Pauli) :
    tensor (n + 1) (p :: ps) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ) (tensor n ps) (pauliBQ p).toMatrix) := rfl

private theorem tensor_mul (n : Nat) (ps qs : List Pauli)
    (hp : ps.length = n) (hq : qs.length = n) :
    tensor n ps * tensor n qs =
      ((ps.zip qs).map (fun ab ↦ phaseScalar (ab.1.mul ab.2).1)).prod •
        tensor n ((ps.zip qs).map (fun ab ↦ pmul2 ab.1 ab.2)) := by
  induction n generalizing ps qs with
  | zero =>
      have hp' := List.length_eq_zero_iff.mp hp
      have hq' := List.length_eq_zero_iff.mp hq
      subst ps
      subst qs
      simp [tensor, opsMat]
  | succ n ih =>
      cases ps with
      | nil => simp at hp
      | cons p ps =>
          cases qs with
          | nil => simp at hq
          | cons q qs =>
              have hps : ps.length = n := by simpa using! hp
              have hqs : qs.length = n := by simpa using! hq
              simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]
              rw [tensor_cons, tensor_cons]
              refine (reindexKron_mul (n := n) (tensor n ps) (tensor n qs)
                (pauliBQ p).toMatrix (pauliBQ q).toMatrix).trans ?_
              rw [ih ps qs hps hqs,
                pauliMatrix_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
              rw [show ∀ (c : ℂ)
                  (M : Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ),
                  Matrix.reindex finProdFinEquiv finProdFinEquiv (c • M) =
                    c • Matrix.reindex finProdFinEquiv finProdFinEquiv M from fun _ _ ↦ rfl]
              rw [tensor_cons]
              congr 1
              exact mul_comm _ _

/-- Signed Pauli multiplication is a matrix homomorphism at the common declared width.
No commutation or real-phase assumption is needed, including on overlapping supports. -/
theorem signedMatrix_mul (n : Nat) (p q : PauliString)
    (hp : p.ops.length = n) (hq : q.ops.length = n) :
    signedMatrix n (p.mul q) = signedMatrix n p * signedMatrix n q := by
  simp only [signedMatrix, pauliAt, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show opsMat n (fun i ↦ pauliBQ ((p.ops[i]?).getD .I)) *
      opsMat n (fun i ↦ pauliBQ ((q.ops[i]?).getD .I)) =
      ((p.ops.zip q.ops).map (fun ab ↦ phaseScalar (ab.1.mul ab.2).1)).prod •
        tensor n ((p.ops.zip q.ops).map (fun ab ↦ pmul2 ab.1 ab.2)) from
      tensor_mul n p.ops q.ops hp hq]
  rw [mul_phase_scalar, mul_ops, smul_smul]
  rw [mul_comm (phaseScalar p.phase) (phaseScalar q.phase)]

private theorem tensor_identity (n : Nat) : tensor n (List.replicate n .I) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, tensor_cons, ih]
      rw [show (pauliBQ .I).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) from
          FormalRV.BQCode.Pauli.toMatrix_I_eq_one,
        Matrix.kroneckerMap_one_one (· * ·) zero_mul mul_zero (one_mul 1), Matrix.reindex_apply]
      exact Matrix.submatrix_one _ finProdFinEquiv.symm.injective

/-- The authoritative width-indexed identity denotes the matrix identity. -/
theorem signedMatrix_identity (n : Nat) : signedMatrix n (PauliString.identity n) = 1 := by
  simpa [signedMatrix, PauliString.identity, pauliAt, phaseScalar, tensor] using! tensor_identity n

/-- Left-to-right multiplication of signed strings preserves the same matrix product order. -/
theorem signedMatrix_foldl (n : Nat) (words : List PauliString) (initial : PauliString)
    (hwords : ∀ p ∈ words, p.ops.length = n) (hinitial : initial.ops.length = n) :
    signedMatrix n (words.foldl PauliString.mul initial) =
      (words.map (signedMatrix n)).foldl (· * ·) (signedMatrix n initial) := by
  induction words generalizing initial with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      · rw [signedMatrix_mul n initial p hinitial (hwords p (by simp))]
      · intro q hq
        exact hwords q (by simp [hq])
      · exact mul_length_eq initial p n hinitial (hwords p (by simp))

/-- Chronological execution applies the first gate first, so later matrices multiply on the left.
This statement retains the sign of noncommuting intermediate products rather than reversing them. -/
theorem signedMatrix_chronological (n : Nat) (words : List PauliString) (initial : PauliString)
    (hwords : ∀ p ∈ words, p.ops.length = n) (hinitial : initial.ops.length = n) :
    signedMatrix n (words.foldl (fun accumulated next ↦ next.mul accumulated) initial) =
      (words.map (signedMatrix n)).foldl (fun accumulated next ↦ next * accumulated)
        (signedMatrix n initial) := by
  induction words generalizing initial with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      · rw [signedMatrix_mul n p initial (hwords p (by simp)) hinitial]
      · intro q hq
        exact hwords q (by simp [hq])
      · exact mul_length_eq p initial n (hwords p (by simp)) hinitial

/-- A complete signed word, seeded with identity, denotes its ordinary matrix product. -/
theorem signedMatrix_product (n : Nat) (words : List PauliString)
    (hwords : ∀ p ∈ words, p.ops.length = n) :
    signedMatrix n (words.foldl PauliString.mul (PauliString.identity n)) =
      (words.map (signedMatrix n)).prod := by
  rw [signedMatrix_foldl n words (PauliString.identity n) hwords
    (by simp [PauliString.identity]), signedMatrix_identity, List.prod_eq_foldl]

/-- A chronological gate word starts at the identity and retains every multiplication phase. -/
theorem signedMatrix_chronological_word (n : Nat) (words : List PauliString)
    (hwords : ∀ p ∈ words, p.ops.length = n) :
    signedMatrix n (words.foldl (fun accumulated next ↦ next.mul accumulated)
      (PauliString.identity n)) =
      (words.map (signedMatrix n)).foldl (fun accumulated next ↦ next * accumulated) 1 := by
  rw [signedMatrix_chronological n words (PauliString.identity n) hwords
    (by simp [PauliString.identity]), signedMatrix_identity]

#verify_clean phaseScalar_mul
#verify_clean pauliMatrix_mul
#verify_clean mul_phase_scalar
#verify_clean signedMatrix_mul
#verify_clean signedMatrix_identity
#verify_clean signedMatrix_foldl
#verify_clean signedMatrix_chronological
#verify_clean signedMatrix_product
#verify_clean signedMatrix_chronological_word

end FormalRV.Compile.PauliWordMatrix
