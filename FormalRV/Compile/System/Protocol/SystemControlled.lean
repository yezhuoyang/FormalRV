import FormalRV.QEC.Semantics.CanonicalSurgery
import FormalRV.PauliRotation.Correctness.SingleQubitRows

/-!
# Controlled-Pauli matrix identities for the check-ancilla instrument

This module gives matrix identities for connecting actual controlled-Pauli instruction sequences to the
existing canonical check-ancilla instrument. `chronologicalProduct` multiplies matrices in execution
order, and `controlled_mul`, `controlled_chronologicalProduct` and `chronologicalProduct_append` show
that a controlled product keeps that order; `controlZ_eq` and `controlled_neg` show that the sign of a
negative controlled target is observable. `targetParity` is the data-parity-controlled X on a check
ancilla (`targetParity_eq`, `targetParity_mul`, `targetParity_chronologicalProduct`,
`targetParity_hermitian`), and `reset_hadamard_plus` prepares the plus density.

## Conventions and scope

The data tensor factor comes first and the control is the final `Fin 2` factor, exactly as in
`CanonicalSurgery.controlledCheck`. These are algebraic bridges, not another system-circuit semantics.
A recognizer must separately identify each actual gate, its control/target addresses and its signed
target operator. Fresh reset, virtual routing and register embedding remain explicit implementation
contracts. Chronological order is preserved: a later matrix multiplies on the left.
-/

namespace FormalRV.Compile.SystemControlled

open Matrix FormalRV.PauliRotation
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem zero_one_projectors_orthogonal :
    projHalf Z1 false * projHalf Z1 true = 0 := by
  rw [projHalf_Z1_false, projHalf_Z1_true]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]

/-- A controlled product preserves the target multiplication order, without commutation premises. -/
theorem controlled_mul (A B : Matrix d d ℂ) :
    controlledCheck A * controlledCheck B = controlledCheck (A * B) := by
  simp only [controlledCheck, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    projHalf_idem Z1_inv, projHalf_orth Z1_inv, zero_one_projectors_orthogonal,
    Matrix.kronecker_zero, zero_add, add_zero]

omit [Fintype d] in
theorem controlled_one : controlledCheck (1 : Matrix d d ℂ) = 1 := by
  rw [controlledCheck, ← Matrix.kronecker_add, projHalf_add, Matrix.one_kronecker_one]

/-- Matrix product in execution order: the first listed gate acts first. -/
noncomputable def chronologicalProduct (operators : List (Matrix d d ℂ)) : Matrix d d ℂ :=
  operators.foldl (fun accumulated next ↦ next * accumulated) 1

/-- The same product rule holds with an arbitrary incoming target matrix. -/
theorem controlled_foldl (operators : List (Matrix d d ℂ)) (initial : Matrix d d ℂ) :
    (operators.map controlledCheck).foldl (fun accumulated next ↦ next * accumulated)
      (controlledCheck initial) =
    controlledCheck (operators.foldl (fun accumulated next ↦ next * accumulated) initial) := by
  induction operators generalizing initial with
  | nil => rfl
  | cons operator operators ih =>
      simp only [List.map_cons, List.foldl_cons, controlled_mul]
      exact ih (operator * initial)

/-- Every controlled primitive is retained in order in the resulting controlled target product. -/
theorem controlled_chronologicalProduct (operators : List (Matrix d d ℂ)) :
    chronologicalProduct (operators.map controlledCheck) =
      controlledCheck (chronologicalProduct operators) := by
  simpa only [chronologicalProduct, controlled_one] using controlled_foldl operators 1

private theorem chronological_foldl_initial (operators : List (Matrix d d ℂ))
    (initial : Matrix d d ℂ) :
    operators.foldl (fun accumulated next ↦ next * accumulated) initial =
      chronologicalProduct operators * initial := by
  induction operators generalizing initial with
  | nil => simp [chronologicalProduct]
  | cons operator operators ih =>
      simp only [List.foldl_cons]
      rw [ih]
      change chronologicalProduct operators * (operator * initial) =
        operators.foldl (fun accumulated next ↦ next * accumulated) (operator * 1) * initial
      rw [ih, Matrix.mul_one, Matrix.mul_assoc]

/-- Concatenating instruction lists composes the later segment after the earlier one. -/
theorem chronologicalProduct_append (before after : List (Matrix d d ℂ)) :
    chronologicalProduct (before ++ after) =
      chronologicalProduct after * chronologicalProduct before := by
  simp only [chronologicalProduct, List.foldl_append]
  exact chronological_foldl_initial after _

omit [Fintype d] in
/-- A Z on the control supplies precisely the sign of a negative controlled target. -/
theorem controlZ_eq :
    (1 : Matrix d d ℂ) ⊗ₖ Z1 = controlledCheck (-1 : Matrix d d ℂ) := by
  simp only [controlledCheck, projHalf_Z1_false, projHalf_Z1_true]
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Z1, Matrix.kroneckerMap_apply]

/-- The compiler's explicit phase correction is observable under control and cannot be erased. -/
theorem controlled_neg (A : Matrix d d ℂ) :
    controlledCheck (-A) = ((1 : Matrix d d ℂ) ⊗ₖ Z1) * controlledCheck A := by
  rw [controlZ_eq, controlled_mul]
  simp only [Matrix.neg_mul, Matrix.one_mul]

/-- The repository's existing Hadamard matrix is Hermitian. -/
theorem hMat_hermitian : hMat.conjTranspose = hMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, Matrix.conjTranspose_apply, Matrix.smul_apply]

/-- Reset to the zero density followed by the existing H matrix gives the required plus density. -/
theorem reset_hadamard_plus :
    hMat * projHalf Z1 false * hMat.conjTranspose = plusState := by
  have hsquare : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hMat_hermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hMat, projHalf_Z1_false, plusState, Matrix.mul_fin_two, Matrix.smul_apply] <;>
    ring_nf <;> norm_num [hsquare]

/-- The data parity controls an X on a final check ancilla. For a single data Z this is
the reversed CNOT used in a CSS Z-check, with the same data-first tensor convention. -/
noncomputable def targetParity (P : Matrix d d ℂ) :
    Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  projHalf P false ⊗ₖ 1 + projHalf P true ⊗ₖ X1

/-- Reversed parity control is diagonal in the check ancilla's X basis. -/
theorem targetParity_eq (P : Matrix d d ℂ) :
    targetParity P = 1 ⊗ₖ projHalf X1 false + P ⊗ₖ projHalf X1 true := by
  simp only [targetParity, projHalf_norm, sgn_false, sgn_true, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.kronecker_add, Matrix.kronecker_smul]
  module

private theorem x_zero_one_projectors_orthogonal :
    projHalf X1 false * projHalf X1 true = 0 := by
  simp only [projHalf_norm, sgn_false, sgn_true, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, X1_inv,
    smul_add, smul_smul]
  module

/-- A reversed-CNOT fan retains the exact chronological data-parity product. -/
theorem targetParity_mul (A B : Matrix d d ℂ) :
    targetParity A * targetParity B = targetParity (A * B) := by
  simp only [targetParity_eq, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    projHalf_idem X1_inv, projHalf_orth X1_inv, x_zero_one_projectors_orthogonal,
    Matrix.kronecker_zero, zero_add, add_zero]

theorem targetParity_one : targetParity (1 : Matrix d d ℂ) = 1 := by
  rw [targetParity_eq, ← Matrix.kronecker_add, projHalf_add, Matrix.one_kronecker_one]

theorem targetParity_foldl (operators : List (Matrix d d ℂ)) (initial : Matrix d d ℂ) :
    (operators.map targetParity).foldl (fun accumulated next ↦ next * accumulated)
      (targetParity initial) =
    targetParity (operators.foldl (fun accumulated next ↦ next * accumulated) initial) := by
  induction operators generalizing initial with
  | nil => rfl
  | cons operator operators ih =>
      simp only [List.map_cons, List.foldl_cons, targetParity_mul]
      exact ih (operator * initial)

theorem targetParity_chronologicalProduct (operators : List (Matrix d d ℂ)) :
    chronologicalProduct (operators.map targetParity) =
      targetParity (chronologicalProduct operators) := by
  simpa only [chronologicalProduct, targetParity_one] using targetParity_foldl operators 1

private theorem projector_hermitian (P : Matrix d d ℂ) (hP : P.conjTranspose = P)
    (b : Bool) : (projHalf P b).conjTranspose = projHalf P b := by
  cases b <;> simp [projHalf, hP]

theorem targetParity_hermitian (P : Matrix d d ℂ) (hP : P.conjTranspose = P) :
    (targetParity P).conjTranspose = targetParity P := by
  have hx : X1.conjTranspose = X1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X1]
  simp only [targetParity, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    projector_hermitian P hP, Matrix.conjTranspose_one, hx]

/-- Reset the check to zero, accumulate data parity into it, measure it in Z, and discard it.
This describes the existing reversed-CNOT extraction pattern with its actual preparation and
readout bases; the resulting branch is connected to the canonical instrument below. -/
noncomputable def extractParity (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  discardAncilla ((1 ⊗ₖ projHalf Z1 b) *
    (targetParity P * (ρ ⊗ₖ projHalf Z1 false) * (targetParity P).conjTranspose) *
      (1 ⊗ₖ projHalf Z1 b))

/-- The zero-prepared, Z-read reversed-CNOT pattern realizes the full projector instrument,
on arbitrary input matrices including data entangled with spectators. -/
theorem extractParity_eq (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool) :
    extractParity P ρ b = projHalf P b * ρ * projHalf P b := by
  unfold extractParity
  rw [targetParity_hermitian P hP]
  simp only [targetParity, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    discardAncilla_add, discardAncilla_tensor, Matrix.mul_assoc]
  cases b <;> norm_num [projHalf_Z1_false, projHalf_Z1_true, X1,
    Matrix.mul_fin_two, Matrix.trace_fin_two]

/-- Both actual CSS check orientations implement the same canonical check instrument. -/
theorem extractParity_eq_extractCheck (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P) (b : Bool) : extractParity P ρ b = extractCheck P ρ b := by
  rw [extractParity_eq P ρ hP, extractCheck_eq P ρ hP]

#verify_clean controlled_mul
#verify_clean controlled_one
#verify_clean controlled_foldl
#verify_clean controlled_chronologicalProduct
#verify_clean chronologicalProduct_append
#verify_clean controlZ_eq
#verify_clean controlled_neg
#verify_clean hMat_hermitian
#verify_clean reset_hadamard_plus
#verify_clean targetParity_eq
#verify_clean targetParity_mul
#verify_clean targetParity_one
#verify_clean targetParity_foldl
#verify_clean targetParity_chronologicalProduct
#verify_clean targetParity_hermitian
#verify_clean extractParity_eq
#verify_clean extractParity_eq_extractCheck

end FormalRV.Compile.SystemControlled
