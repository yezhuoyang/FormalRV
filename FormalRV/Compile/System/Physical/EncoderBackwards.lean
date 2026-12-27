import FormalRV.Compile.System.Physical.EncoderZeroState

/-!
# Backwards validation of addressed Clifford encoder words

This module gives sound backwards validation of arbitrary-width addressed Clifford words. `undo` and
`reverse` invert a word (`matrix_undo`, `reverse_matrix`), whose chronological product is an isometry
and coisometry (`word_isometry`, `word_coisometry`). Acceptance by `check` is an executable signed
tableau computation (`pullback`), and `check_sound` concludes about the actual normalized zero state
acted on by the existing chronological product of placed physical gate matrices; the checker discharges
the zero-state precondition instead of asking callers to assume it.
-/

namespace FormalRV.Compile.EncoderBackwards

open Matrix FormalRV.Framework.PauliSem
open SignedEncoderTableau
open scoped Kronecker

def inverseStep : SignedEncoderWord.Step → SignedEncoderWord.Step
  | .control g => .control (SignedEncoderPrimitives.inverse g)
  | .target g => .target (SignedEncoderPrimitives.inverse g)
  | .cnot => .cnot

theorem local_inverse (g : SignedEncoderWord.Step) :
    SignedEncoderWord.matrix (inverseStep g) = (SignedEncoderWord.matrix g)ᴴ := by
  cases g with
  | control g =>
      simp only [inverseStep, SignedEncoderWord.matrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, SignedEncoderPrimitives.single_dagger]
  | target g =>
      simp only [inverseStep, SignedEncoderWord.matrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, SignedEncoderPrimitives.single_dagger]
  | cnot =>
      symm
      exact FormalRV.QEC.Semantics.CanonicalSurgery.controlledCheck_hermitian _
        (PPM.Semantics.PPMDenote.pauli_conjTranspose (SignedPauliMatrix.pauliBQ .X))

def undo {n : Nat} (a : Instruction n) : Instruction n := {a with gate := inverseStep a.gate}

theorem matrix_undo {n : Nat} (a : Instruction n) : matrix (undo a) = (matrix a)ᴴ := by
  simp only [matrix, undo, SignedEncoderTensor.placed, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, local_inverse]

theorem matrix_isometry {n : Nat} (a : Instruction n) : (matrix a)ᴴ * matrix a = 1 :=
  EncoderConjugation.reindex_isometry _ _ (SignedEncoderTensor.placed_isometry n a.gate)

theorem matrix_coisometry {n : Nat} (a : Instruction n) : matrix a * (matrix a)ᴴ = 1 := by
  simpa only [matrix_undo, Matrix.conjTranspose_conjTranspose] using! matrix_isometry (undo a)

def reverse {n : Nat} (gs : List (Instruction n)) := gs.reverse.map undo

theorem reverse_matrix {n : Nat} (gs : List (Instruction n)) :
    SystemControlled.chronologicalProduct ((reverse gs).map matrix) =
      (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ := by
  induction gs with
  | nil => simp [reverse, SystemControlled.chronologicalProduct]
  | cons g gs ih =>
      simp only [reverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        SystemControlled.chronologicalProduct_append, EncoderConjugation.product_cons,
        Matrix.conjTranspose_mul] at *
      rw [ih, matrix_undo]
      simp [SystemControlled.chronologicalProduct]

theorem word_isometry {n : Nat} (gs : List (Instruction n)) :
    (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ *
      SystemControlled.chronologicalProduct (gs.map matrix) = 1 := by
  apply EncoderConjugation.word_isometry
  intro U hU
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hU
  exact matrix_isometry g

theorem word_coisometry {n : Nat} (gs : List (Instruction n)) :
    SystemControlled.chronologicalProduct (gs.map matrix) *
      (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ = 1 := by
  simpa only [reverse_matrix, Matrix.conjTranspose_conjTranspose] using!
    word_isometry (reverse gs)

def check {n : Nat} (gs : List (Instruction n)) (r : Row n) : Bool :=
  EncoderZeroState.ready ((reverse gs).foldl update r)

theorem pullback {n : Nat} (gs : List (Instruction n)) (r : Row n) :
    (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ * observable r *
      SystemControlled.chronologicalProduct (gs.map matrix) =
      observable ((reverse gs).foldl update r) := by
  simpa only [reverse_matrix, Matrix.conjTranspose_conjTranspose] using! word (reverse gs) r

/-- The checker discharges the zero-state precondition instead of asking callers to assume it. -/
theorem check_sound {n : Nat} (gs : List (Instruction n)) (r : Row n) (h : check gs r = true) :
    observable r *ᵥ
        (SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ EncoderZeroState.state (n + 2)) =
      SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ EncoderZeroState.state (n + 2) := by
  have hz := EncoderZeroState.ready_sound _ h
  let U := SystemControlled.chronologicalProduct (gs.map matrix)
  have intertwine : observable r * U = U * observable ((reverse gs).foldl update r) := by
    rw [← pullback]
    have hu : U * Uᴴ = 1 := word_coisometry gs
    change observable r * U = U * (Uᴴ * observable r * U)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  change observable r *ᵥ (U *ᵥ _) = U *ᵥ _
  rw [Matrix.mulVec_mulVec, intertwine, ← Matrix.mulVec_mulVec, hz]

theorem normalized {n : Nat} (gs : List (Instruction n)) :
    let v := SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ
      EncoderZeroState.state (n + 2)
    star v ⬝ᵥ v = 1 := by
  dsimp only
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    word_isometry, Matrix.vecMul_one]
  exact EncoderZeroState.normalized _

#verify_clean local_inverse
#verify_clean matrix_undo
#verify_clean matrix_isometry
#verify_clean matrix_coisometry
#verify_clean reverse_matrix
#verify_clean word_isometry
#verify_clean word_coisometry
#verify_clean pullback
#verify_clean check_sound
#verify_clean normalized

end FormalRV.Compile.EncoderBackwards
