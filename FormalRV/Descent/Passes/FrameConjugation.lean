import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The Clifford-frame rules of Pauli-based computation, as matrix identities

The frame passes (docs/design/CLIFFORD_FRAME_PBC.md) keep a unitary frame `U` with
`original = U ∘ executed`. Each rule replaces an operation on axis `P` by the same operation on
`Q`, where `P * U = U * Q` (that is `Uᴴ P U = Q` for unitary `U`). The lemmas below are the
per-rule facts: instruments (recorded measurements), Pauli rotations and Pauli frames commute
with the frame in that form, and a diagonal frame reduces to a Pauli after a measurement whose
projector it acts on as that Pauli.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormalRV.Descent.Passes.FrameConjugation

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation of a density matrix by `U`. -/
noncomputable def conjU (U ρ : Matrix n n ℂ) : Matrix n n ℂ := U * ρ * Uᴴ

/-- A two-outcome instrument: Kraus operator `K b`, with the record written by `R b`. -/
noncomputable def instr (R K : Bool → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ b : Bool, conjU (R b * K b) ρ

theorem conjU_conjU (A B ρ : Matrix n n ℂ) : conjU A (conjU B ρ) = conjU (A * B) ρ := by
  simp only [conjU, conjTranspose_mul, Matrix.mul_assoc]

/-- The frame rule for instruments: running the instrument after the frame `U` equals running
the conjugated instrument first and the frame after it. -/
theorem instr_conj (U : Matrix n n ℂ) (R K K' : Bool → Matrix n n ℂ)
    (hR : ∀ b, R b * U = U * R b) (hK : ∀ b, K b * U = U * K' b) (ρ : Matrix n n ℂ) :
    instr R K (conjU U ρ) = conjU U (instr R K' ρ) := by
  have hterm : ∀ b, conjU (R b * K b) (conjU U ρ) = conjU U (conjU (R b * K' b) ρ) := by
    intro b
    rw [conjU_conjU, conjU_conjU, Matrix.mul_assoc, hK b, ← Matrix.mul_assoc, hR b,
      Matrix.mul_assoc]
  simp only [instr, hterm]
  simp only [conjU, Finset.mul_sum, Finset.sum_mul]

/-- The projector onto the `(-1)^b` eigenspace of an involution `P`. -/
noncomputable def proj (P : Matrix n n ℂ) (b : Bool) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • P)

/-- Projectors follow their axis through the frame. No unitarity is needed. -/
theorem proj_conj (U P Q : Matrix n n ℂ) (h : P * U = U * Q) (b : Bool) :
    proj P b * U = U * proj Q b := by
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h]

/-- The Pauli rotation `cos θ + i sin θ P` (equal to `exp (i θ P)` when `P * P = 1`). -/
noncomputable def rot (θ : ℝ) (P : Matrix n n ℂ) : Matrix n n ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) + ((Complex.I * Real.sin θ : ℂ)) • P

/-- Rotations follow their axis through the frame: a quarter stays a quarter, a π/8 stays a π/8. -/
theorem rot_conj (U P Q : Matrix n n ℂ) (h : P * U = U * Q) (θ : ℝ) :
    rot θ P * U = U * rot θ Q := by
  simp only [rot, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

/-- A Pauli frame statement `frame P` executed as `frame Q`. -/
theorem pauli_conj (U P Q ρ : Matrix n n ℂ) (h : P * U = U * Q) :
    conjU P (conjU U ρ) = conjU U (conjU Q ρ) := by
  rw [conjU_conjU, conjU_conjU, h]

/-- The measurement rule of the pass: measuring `P` after the frame is measuring `Q = Uᴴ P U`
before it, with the same record. -/
theorem measure_conj (U P Q : Matrix n n ℂ) (R : Bool → Matrix n n ℂ)
    (hR : ∀ b, R b * U = U * R b) (h : P * U = U * Q) (ρ : Matrix n n ℂ) :
    instr R (proj P) (conjU U ρ) = conjU U (instr R (proj Q) ρ) :=
  instr_conj U R (proj P) (proj Q) hR (fun b ↦ proj_conj U P Q h b) ρ

/-- Frame reduction: a frame `D` that acts on the range of each Kraus operator `Pr b` as `S b`
may be replaced, after the instrument, by `S b` on that branch. This is how a diagonal frame
becomes a Pauli frame once a qubit it couples to is measured in `Z`. -/
theorem reduce (D : Matrix n n ℂ) (R Pr S : Bool → Matrix n n ℂ)
    (hR : ∀ b, D * R b = R b * D) (hD : ∀ b, D * Pr b = S b * Pr b) (ρ : Matrix n n ℂ) :
    conjU D (instr R Pr ρ) = instr R (fun b ↦ S b * Pr b) ρ := by
  have hterm : ∀ b, conjU D (conjU (R b * Pr b) ρ) = conjU (R b * (S b * Pr b)) ρ := by
    intro b
    rw [conjU_conjU, ← Matrix.mul_assoc, hR b, Matrix.mul_assoc, hD b]
  simp only [instr, ← hterm]
  simp only [conjU, Finset.mul_sum, Finset.sum_mul]

end FormalRV.Descent.Passes.FrameConjugation
