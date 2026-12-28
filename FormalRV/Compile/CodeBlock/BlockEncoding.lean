import FormalRV.Compile.CodeBlock.ExactMatrixCompleteness
import FormalRV.Compile.Preparation.PreparationTrace

/-!
# Complete block encoders under tensor product and virtual layout

This module defines the complete block-encoder `Certificate` and shows that complete encoders
compose by tensor product (`pair`, `pair_intertwines`) and arbitrary bijective virtual layout
(`reindex`, `reindex_intertwines`). Constructors (`ofExact`, `identity`) consume checked local code
evidence; they never recheck a whole-program dense Gram matrix. Completeness refers to every common
fixed vector, not only product states (`Certificate.projector_fixed`, `Certificate.range_iff`), so
the density laws retain off-diagonal terms and entanglement across blocks and external spectators:
`spectator_measurement` allows an arbitrary joint matrix on the logical input and its spectators.
-/

namespace FormalRV.Compile.BlockEncoding

open EncodingIsometry PreparationTrace
open scoped Matrix Kronecker

variable {P Q L M : Type*} [Fintype P] [Fintype Q] [Fintype L] [Fintype M]
  [DecidableEq P] [DecidableEq Q] [DecidableEq L] [DecidableEq M]

structure Certificate (P L : Type*) [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] where
  matrix : Matrix P L ℂ
  checks : List (Matrix P P ℂ)
  isometry : matrix.conjTranspose * matrix = 1
  fixed : ∀ S ∈ checks, S * matrix = matrix
  complete : matrix * matrix.conjTranspose = projector checks

private theorem projector_declared (code : FormalRV.QParamQEC.Syntax.CodeBlock) :
    projector (code.stabs.map fun op ↦ SignedPauliMatrix.signedMatrix code.n
      (CodeInterpretation.denseOper code.n op)) =
      (1 / 2 : ℂ) ^ code.stabs.length •
        EncodingCompleteness.projectorSum code.n code.stabs := by
  generalize code.stabs = ops
  induction ops with
  | nil => simp [projector, EncodingCompleteness.projectorSum]
  | cons op ops ih =>
      simp only [List.map_cons, projector, List.prod_cons] at ih ⊢
      rw [ih]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        EncodingCompleteness.projectorSum, List.length_cons, pow_succ]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- A kernel-checked signed code certificate supplies every premise of a block leaf. -/
noncomputable def ofExact (c : ExactMatrixCompleteness.Certificate code) :
    Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)) where
  matrix := c.encoder.matrix
  checks := code.stabs.map fun op ↦ SignedPauliMatrix.signedMatrix code.n
    (CodeInterpretation.denseOper code.n op)
  isometry := c.encoder.isometry
  fixed := by
    intro S hS
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hS
    exact c.stabilizer op hop
  complete := by
    rw [projector_declared, ← c.scaled_projector, smul_smul, ← mul_pow]
    norm_num

/-- Unencoded external systems require no checks or assumptions about their input state. -/
noncomputable def identity (P : Type*) [Fintype P] [DecidableEq P] : Certificate P P where
  matrix := 1
  checks := []
  isometry := by simp
  fixed := by simp
  complete := by simp [projector]

private theorem projector_left (checks : List (Matrix P P ℂ)) :
    projector (checks.map fun S ↦ S ⊗ₖ (1 : Matrix Q Q ℂ)) =
      projector checks ⊗ₖ (1 : Matrix Q Q ℂ) := by
  induction checks with
  | nil => simp [projector]
  | cons S checks ih =>
      change ((1 / 2 : ℂ) • (1 + S ⊗ₖ (1 : Matrix Q Q ℂ))) *
        projector (checks.map fun T ↦ T ⊗ₖ (1 : Matrix Q Q ℂ)) = _
      rw [ih]
      have hh : (1 / 2 : ℂ) • (1 + S ⊗ₖ (1 : Matrix Q Q ℂ)) =
          ((1 / 2 : ℂ) • (1 + S)) ⊗ₖ (1 : Matrix Q Q ℂ) := by
        rw [Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.one_kronecker_one]
      rw [hh, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rfl

private theorem projector_right (checks : List (Matrix Q Q ℂ)) :
    projector (checks.map fun S ↦ (1 : Matrix P P ℂ) ⊗ₖ S) =
      (1 : Matrix P P ℂ) ⊗ₖ projector checks := by
  induction checks with
  | nil => simp [projector]
  | cons S checks ih =>
      change ((1 / 2 : ℂ) • (1 + (1 : Matrix P P ℂ) ⊗ₖ S)) *
        projector (checks.map fun T ↦ (1 : Matrix P P ℂ) ⊗ₖ T) = _
      rw [ih]
      have hh : (1 / 2 : ℂ) • (1 + (1 : Matrix P P ℂ) ⊗ₖ S) =
          (1 : Matrix P P ℂ) ⊗ₖ ((1 / 2 : ℂ) • (1 + S)) := by
        rw [Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.one_kronecker_one]
      rw [hh, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rfl

/-- The proof size follows the block tree; no composite finite matrix check is performed. -/
noncomputable def pair (c : Certificate P L) (d : Certificate Q M) :
    Certificate (P × Q) (L × M) where
  matrix := c.matrix ⊗ₖ d.matrix
  checks := (c.checks.map fun S ↦ S ⊗ₖ (1 : Matrix Q Q ℂ)) ++
    (d.checks.map fun S ↦ (1 : Matrix P P ℂ) ⊗ₖ S)
  isometry := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      c.isometry, d.isometry, Matrix.one_kronecker_one]
  fixed := by
    intro S hS
    rcases List.mem_append.mp hS with hl | hr
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hl
      rw [← Matrix.mul_kronecker_mul, c.fixed T hT, Matrix.one_mul]
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hr
      rw [← Matrix.mul_kronecker_mul, d.fixed T hT, Matrix.one_mul]
  complete := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      c.complete, d.complete]
    have ha (xs ys : List (Matrix (P × Q) (P × Q) ℂ)) :
        projector (xs ++ ys) = projector xs * projector ys := by
      simp [projector, List.prod_append]
    rw [ha, projector_left, projector_right, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]

/-- Both physical and logical basis layouts are explicit bijections, with no geometry premise. -/
noncomputable def reindex (c : Certificate P L) (physical : Q ≃ P) (logical : M ≃ L) :
    Certificate Q M where
  matrix := c.matrix.submatrix physical logical
  checks := c.checks.map fun S ↦ S.submatrix physical physical
  isometry := by
    simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, c.isometry]
    simp
  fixed := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    rw [Matrix.submatrix_mul_equiv, c.fixed T hT]
  complete := by
    simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, c.complete]
    induction c.checks with
    | nil => simp [projector]
    | cons S checks ih =>
        simp only [projector, List.map_cons, List.prod_cons] at ih ⊢
        rw [← Matrix.submatrix_mul_equiv _ _ physical physical physical, ih]
        congr 1
        simp [Matrix.submatrix_add, Matrix.submatrix_smul]

theorem Certificate.projector_fixed (c : Certificate P L) (v : P → ℂ)
    (hv : ∀ S ∈ c.checks, S *ᵥ v = v) : (c.matrix * c.matrix.conjTranspose) *ᵥ v = v := by
  rw [c.complete]
  generalize c.checks = checks at hv ⊢
  induction checks with
  | nil => simp [projector]
  | cons S checks ih =>
      have hs := hv S List.mem_cons_self
      have ht := ih (fun T hT ↦ hv T (List.mem_cons_of_mem S hT))
      change (((1 / 2 : ℂ) • (1 + S)) * projector checks) *ᵥ v = v
      rw [← Matrix.mulVec_mulVec, ht, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, hs]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring

theorem Certificate.range_iff (c : Certificate P L) (v : P → ℂ) :
    (∃ logical, c.matrix *ᵥ logical = v) ↔ ∀ S ∈ c.checks, S *ᵥ v = v := by
  constructor
  · rintro ⟨logical, rfl⟩ S hS
    rw [Matrix.mulVec_mulVec, c.fixed S hS]
  · intro hv
    exact ⟨c.matrix.conjTranspose *ᵥ v, by
      rw [Matrix.mulVec_mulVec]; exact c.projector_fixed v hv⟩

omit [DecidableEq P] [DecidableEq Q] [DecidableEq L] [DecidableEq M] in
theorem pair_intertwines (E : Matrix P L ℂ) (F : Matrix Q M ℂ)
    (A : Matrix P P ℂ) (B : Matrix Q Q ℂ) (a : Matrix L L ℂ) (b : Matrix M M ℂ)
    (ha : A * E = E * a) (hb : B * F = F * b) :
    (A ⊗ₖ B) * (E ⊗ₖ F) = (E ⊗ₖ F) * (a ⊗ₖ b) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ha, hb]

omit [DecidableEq P] [DecidableEq Q] [DecidableEq L] [DecidableEq M] in
theorem reindex_intertwines (E : Matrix P L ℂ) (A : Matrix P P ℂ) (a : Matrix L L ℂ)
    (h : A * E = E * a) (physical : Q ≃ P) (logical : M ≃ L) :
    A.submatrix physical physical * E.submatrix physical logical =
      E.submatrix physical logical * a.submatrix logical logical := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- Spectators may be entangled with the logical input: rho is an arbitrary joint matrix. -/
theorem spectator_measurement (c : Certificate P L) (A : Matrix P P ℂ)
    (a : Matrix L L ℂ) (h : A * c.matrix = c.matrix * a)
    (outcome : Bool) (ρ : Matrix (L × Q) (L × Q) ℂ) :
    FormalRV.PauliRotation.projHalf (A ⊗ₖ (1 : Matrix Q Q ℂ)) outcome *
        encodeDensity (pair c (identity Q)).matrix ρ *
        (FormalRV.PauliRotation.projHalf (A ⊗ₖ (1 : Matrix Q Q ℂ)) outcome).conjTranspose =
      encodeDensity (pair c (identity Q)).matrix
        (FormalRV.PauliRotation.projHalf (a ⊗ₖ (1 : Matrix Q Q ℂ)) outcome * ρ *
          (FormalRV.PauliRotation.projHalf (a ⊗ₖ (1 : Matrix Q Q ℂ)) outcome).conjTranspose) := by
  apply measurement_transport
  exact pair_intertwines _ _ _ _ _ _ h (by simp)

#verify_clean ofExact
#verify_clean identity
#verify_clean pair
#verify_clean reindex
#verify_clean Certificate.range_iff
#verify_clean pair_intertwines
#verify_clean reindex_intertwines
#verify_clean spectator_measurement

end FormalRV.Compile.BlockEncoding
