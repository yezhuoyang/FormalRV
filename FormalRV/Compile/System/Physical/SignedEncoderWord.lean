import FormalRV.Compile.System.Physical.SignedEncoderPrimitives
import FormalRV.Compile.System.Physical.EncoderConjugation

/-!
# Executable signed two-wire tableau updates

This module defines executable signed two-wire tableau updates (`Step`, `update` on a `Label`),
composed against the existing physical matrices (`matrix`, `observable`). `localLaw` and `word` show
that the computed result is the exact conjugated observable for all signed rows and all finite words,
and `word_isometry` and `word_eigenstate` follow; `cnot_negative`, `phase_bell_rows` and
`reversed_phase_changes_state` are concrete checks. The two wires may be embedded alongside spectators
using `EncoderConjugation.spectator` and `EncoderConjugation.reindex`. Connecting arbitrary compiler
addresses to such embeddings is still required; a two-wire word theorem is not a universal CSS synthesis
certificate.
-/

namespace FormalRV.Compile.SignedEncoderWord

open Matrix FormalRV.Framework.PauliSem SignedPauliMatrix SignedEncoderPrimitives
open scoped Kronecker

abbrev Label := Phase × Pauli × Pauli

inductive Step where
  | control (g : Single)
  | target (g : Single)
  | cnot
  deriving DecidableEq, BEq, Repr

def update (p : Label) : Step → Label
  | .control g =>
    let q := single g p.2.1
    (p.1.mul q.1, q.2, p.2.2)
  | .target g =>
    let q := single g p.2.2
    (p.1.mul q.1, p.2.1, q.2)
  | .cnot =>
    let q := cnot p.2.1 p.2.2
    (p.1.mul q.1, q.2.1, q.2.2)

noncomputable def matrix : Step → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | .control g => 1 ⊗ₖ gate g
  | .target g => gate g ⊗ₖ 1
  | .cnot => cx

noncomputable def observable (p : Label) := phaseScalar p.1 • pair p.2.1 p.2.2

theorem scalar_mul (a b : Phase) : phaseScalar (a.mul b) = phaseScalar a * phaseScalar b := by
  cases a <;> cases b <;> norm_num [Phase.mul, phaseScalar]

theorem localLaw (g : Step) (p : Label) :
    matrix g * observable p * (matrix g)ᴴ = observable (update p g) := by
  rcases p with ⟨s, c, t⟩
  cases g with
  | control g =>
      simp only [matrix, observable, pair, update, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        single_conjugation, Matrix.kronecker_smul, smul_smul, scalar_mul]
  | target g =>
      simp only [matrix, observable, pair, update, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        single_conjugation, Matrix.smul_kronecker, smul_smul, scalar_mul]
  | cnot =>
      simp only [matrix, observable, update, Matrix.mul_smul, Matrix.smul_mul,
        cnot_conjugation, smul_smul, scalar_mul]

/-- All signed rows, all finite words: the computed result is the exact conjugated observable. -/
theorem word (gs : List Step) (p : Label) :
    SystemControlled.chronologicalProduct (gs.map matrix) * observable p *
        (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ =
      observable (gs.foldl update p) :=
  EncoderConjugation.word matrix observable update localLaw gs p

theorem single_isometry (g : Single) : (gate g)ᴴ * gate g = 1 := by
  rw [single_dagger]
  cases g with
  | h =>
      simpa [gate, inverse, FormalRV.Framework.σi_eq_one] using!
        FormalRV.Framework.hMatrix_mul_hMatrix
  | s =>
      simpa [gate, inverse, FormalRV.Framework.σi_eq_one] using!
        FormalRV.Framework.sdagMatrix_mul_sMatrix
  | sdg =>
      simpa [gate, inverse, FormalRV.Framework.σi_eq_one] using!
        FormalRV.Framework.sMatrix_mul_sdagMatrix
  | x =>
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [gate, inverse, FormalRV.Framework.σx,
        Matrix.mul_fin_two]

theorem matrix_isometry (g : Step) : (matrix g)ᴴ * matrix g = 1 := by
  cases g with
  | control g =>
      simp only [matrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, single_isometry,
        Matrix.one_kronecker_one]
  | target g =>
      simp only [matrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, single_isometry,
        Matrix.one_kronecker_one]
  | cnot =>
      dsimp only [matrix, cx, pauli]
      rw [FormalRV.QEC.Semantics.CanonicalSurgery.controlledCheck_hermitian _
        (PPM.Semantics.PPMDenote.pauli_conjTranspose (pauliBQ .X))]
      apply FormalRV.QEC.Semantics.CanonicalSurgery.controlledCheck_involution
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pauli, pauliBQ, FormalRV.BQCode.Pauli.toMatrix, Matrix.mul_fin_two]

theorem word_isometry (gs : List Step) :
    (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ *
      SystemControlled.chronologicalProduct (gs.map matrix) = 1 := by
  apply EncoderConjugation.word_isometry
  intro U hU
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hU
  exact matrix_isometry g

theorem word_eigenstate (gs : List Step) (p : Label) (v : Fin 2 × Fin 2 → ℂ)
    (hv : observable p *ᵥ v = v) :
    observable (gs.foldl update p) *ᵥ
      (SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ v) =
      SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ v := by
  simpa using! EncoderConjugation.eigenstate _ _ _ v 1 (word_isometry gs) (word gs p)
    (by simpa using! hv)

theorem cnot_negative : update (.plus, .X, .Z) .cnot = (.minus, .Y, .Y) := by
  decide +kernel

/-- H then S then CNOT prepares the signed Y/X and Z/Z stabilizers of a phase Bell state. -/
theorem phase_bell_rows :
    [.control .h, .control .s, .cnot].foldl update (.plus, .Z, .I) =
        (.plus, .Y, .X) ∧
    [.control .h, .control .s, .cnot].foldl update (.plus, .I, .Z) =
        (.plus, .Z, .Z) := by
  decide +kernel

theorem reversed_phase_changes_state :
    [.control .h, .control .sdg, .cnot].foldl update (.plus, .Z, .I) =
      (.minus, .Y, .X) := by
  decide +kernel

#verify_clean scalar_mul
#verify_clean localLaw
#verify_clean word
#verify_clean single_isometry
#verify_clean matrix_isometry
#verify_clean word_isometry
#verify_clean word_eigenstate
#verify_clean cnot_negative
#verify_clean phase_bell_rows
#verify_clean reversed_phase_changes_state

end FormalRV.Compile.SignedEncoderWord
