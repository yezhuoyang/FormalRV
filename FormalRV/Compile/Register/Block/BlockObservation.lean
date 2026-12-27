import FormalRV.Compile.Register.Encoded.EncodedResourceReset
import FormalRV.Compile.Preparation.PreparationInitial

/-!
# Initial and output observations from a block encoder

This module constructs the quantum part of initial and output certificates from a complete signed block
encoder and a logical subsystem split. `observation` traces out the hidden logical slots (`reduce`, `run`,
`trace`), and `initial` and `initialCertificate` give the initial encoding with `initial_isometry`,
`initial_recovers` and `initial_codespace`; logical intertwining generates each Kraus output-action equation
(`operator_action`, `initial_action`). No dense quantum equation, normalization, or observation operator is
supplied by an example.
-/

namespace FormalRV.Compile.BlockObservation

open EncodingIsometry ObservedPreparationExecution
open scoped Matrix BigOperators Kronecker

variable {P H L : Type*} [Fintype P] [Fintype H] [Fintype L]
  [DecidableEq P] [DecidableEq H] [DecidableEq L]

noncomputable def observation (c : BlockEncoding.Certificate P (H × L)) : Kraus P L where
  count := Fintype.card H
  operator i := c.matrix.conjTranspose.submatrix
    (fun l ↦ ((Fintype.equivFin H).symm i, l)) id

noncomputable def reduce (ρ : Matrix (H × L) (H × L) ℂ) : Matrix L L ℂ :=
  fun i j ↦ ∑ h, ρ (h, i) (h, j)

theorem run (c : BlockEncoding.Certificate P (H × L)) (ρ : Matrix P P ℂ) :
    (observation c).run ρ = reduce (c.matrix.conjTranspose * ρ * c.matrix) := by
  ext i j
  simp only [Kraus.run, observation, Matrix.sum_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_conjTranspose]
  have hs (h : H) :
      (c.matrix.conjTranspose.submatrix (fun l ↦ (h, l)) id * ρ *
        c.matrix.submatrix id (fun l ↦ (h, l))) i j =
        (c.matrix.conjTranspose * ρ * c.matrix) (h, i) (h, j) := by
    simp [Matrix.mul_apply]
  simp only [hs, reduce]
  exact Fintype.sum_equiv (Fintype.equivFin H).symm _ _ (fun _ ↦ rfl)

omit [DecidableEq H] [DecidableEq L] in
theorem reduce_trace (ρ : Matrix (H × L) (H × L) ℂ) :
    Matrix.trace (reduce ρ) = Matrix.trace ρ := by
  simp only [Matrix.trace, Matrix.diag, reduce, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace (c : BlockEncoding.Certificate P (H × L)) (ρ : Matrix P P ℂ)
    (h : ∀ A ∈ c.checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((observation c).run ρ) = Matrix.trace ρ := by
  rw [run, reduce_trace]
  have hr := EncodedActiveReset.reconstruct c ρ h
  rw [← trace_encode c.matrix c.isometry (c.matrix.conjTranspose * ρ * c.matrix), hr]

noncomputable def initial (c : BlockEncoding.Certificate P (H × L)) (hidden : H) :
    Matrix P L ℂ := c.matrix.submatrix id (fun l ↦ (hidden, l))

theorem initial_isometry (c : BlockEncoding.Certificate P (H × L)) (hidden : H) :
    (initial c hidden).conjTranspose * initial c hidden = 1 := by
  change c.matrix.conjTranspose.submatrix (fun l ↦ (hidden, l)) (Equiv.refl _) *
    c.matrix.submatrix (Equiv.refl _) (fun l ↦ (hidden, l)) = 1
  rw [Matrix.submatrix_mul_equiv, c.isometry]
  ext i j
  simp [Matrix.one_apply]

noncomputable def initialCertificate (c : BlockEncoding.Certificate P (H × L)) (hidden : H) :
    PreparationInitial.Certificate (observation c) (initial c hidden) where
  selected := Fintype.equivFin H hidden
  equation := by
    intro i
    change c.matrix.conjTranspose.submatrix
      (fun l ↦ ((Fintype.equivFin H).symm i, l)) (Equiv.refl _) *
        c.matrix.submatrix (Equiv.refl _) (fun l ↦ (hidden, l)) = _
    rw [Matrix.submatrix_mul_equiv, c.isometry]
    ext a b
    by_cases hi : i = Fintype.equivFin H hidden
    · rw [ite_eq_left hi]
      simp [hi, Matrix.one_apply]
    · have hh : (Fintype.equivFin H).symm i ≠ hidden := by
        intro h
        exact hi ((Fintype.equivFin H).symm.injective (h.trans
          ((Fintype.equivFin H).symm_apply_apply hidden).symm))
      simp [hi, hh]

theorem initial_recovers (c : BlockEncoding.Certificate P (H × L)) (hidden : H)
    (ρ : Matrix L L ℂ) :
    (observation c).run (encodeDensity (initial c hidden) ρ) = ρ :=
  (initialCertificate c hidden).correct _ _ ρ

theorem initial_codespace (c : BlockEncoding.Certificate P (H × L)) (hidden : H)
    (ρ : Matrix L L ℂ) : ∀ A ∈ c.checks,
      A * encodeDensity (initial c hidden) ρ = encodeDensity (initial c hidden) ρ ∧
      encodeDensity (initial c hidden) ρ * A.conjTranspose =
        encodeDensity (initial c hidden) ρ := by
  intro A hA
  have h : A * initial c hidden = initial c hidden := by
    have hh := congrArg (fun M ↦ M.submatrix id (fun l ↦ (hidden, l))) (c.fixed A hA)
    simpa only [initial, ← Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _)
      (fun l ↦ (hidden, l)), Equiv.refl_apply, Matrix.submatrix_id_id] using! hh
  constructor
  · simp only [encodeDensity, ← Matrix.mul_assoc, h]
  · have hh := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul] at hh
    simp only [encodeDensity, Matrix.mul_assoc, hh]

/-- M1 logical intertwining generates each Kraus output-action equation. -/
theorem operator_action (c : BlockEncoding.Certificate P (H × L))
    (A : Matrix P P ℂ) (a : Matrix L L ℂ) (hA : A.conjTranspose = A)
    (ha : a.conjTranspose = a) (h : A * c.matrix = c.matrix * ((1 : Matrix H H ℂ) ⊗ₖ a))
    (i : Fin (observation c).count) :
    (observation c).operator i * A = a * (observation c).operator i ∧
      A * ((observation c).operator i).conjTranspose =
        ((observation c).operator i).conjTranspose * a := by
  have hd := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, hA, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ha] at hd
  have hl : (observation c).operator i * A = a * (observation c).operator i := by
    ext x y
    have hh := congrArg (fun M ↦ M ((Fintype.equivFin H).symm i, x) y) hd
    simpa [observation, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul] using! hh
  refine ⟨hl, ?_⟩
  simpa only [Matrix.conjTranspose_mul, hA, ha] using! congrArg Matrix.conjTranspose hl

theorem initial_action (c : BlockEncoding.Certificate P (H × L)) (hidden : H)
    (A : Matrix P P ℂ) (a : Matrix L L ℂ)
    (h : A * c.matrix = c.matrix * ((1 : Matrix H H ℂ) ⊗ₖ a)) :
    A * initial c hidden = initial c hidden * a := by
  ext x y
  have hh := congrArg (fun M ↦ M x (hidden, y)) h
  simpa [initial, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul] using! hh

#verify_clean run
#verify_clean reduce_trace
#verify_clean trace
#verify_clean initial_isometry
#verify_clean initialCertificate
#verify_clean initial_recovers
#verify_clean initial_codespace
#verify_clean operator_action
#verify_clean initial_action

end FormalRV.Compile.BlockObservation
