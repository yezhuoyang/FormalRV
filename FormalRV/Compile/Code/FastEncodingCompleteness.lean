import FormalRV.Compile.Code.EncodingCompleteness
import FormalRV.Compile.Code.ExactPauliAction

/-!
# Sparse exact stabilizer projector columns

Each `(I+S)` factor adds the existing column to its signed Pauli permutation. An ordinary
computable association list combines coincident destinations, including all Gaussian phases.
This checker proves the original exact projector equality without dense matrix products.
-/

namespace FormalRV.Compile.FastEncodingCompleteness

open FormalRV.Framework.PauliSem
open FormalRV.QParamQEC.Syntax
open CodeInterpretation ExactCodeEncoder EncodingCompleteness
open scoped Matrix

local notation "GI" => GaussianInt

abbrev Sparse (P : Type*) := List (P × GI)

def values {P : Type*} [DecidableEq P] : Sparse P → P → GI
  | [] => 0
  | (j, c) :: xs => Pi.single j c + values xs

/-- Merge equal destinations without dropping or approximating phase coefficients. -/
def insert {P : Type*} [DecidableEq P] (j : P) (c : GI) : Sparse P → Sparse P
  | [] => [(j, c)]
  | (k, d) :: xs => if j = k then (k, c + d) :: xs else (k, d) :: insert j c xs

theorem values_insert {P : Type*} [DecidableEq P] (j : P) (c : GI) (xs : Sparse P) :
    values (insert j c xs) = Pi.single j c + values xs := by
  induction xs with
  | nil => simp [insert, values]
  | cons item xs ih =>
      obtain ⟨k, d⟩ := item
      by_cases hjk : j = k
      · subst k
        simp [insert, values, Pi.single_add, add_assoc]
      · simp only [insert, ite_eq_right hjk, values, ih]
        abel

def add {P : Type*} [DecidableEq P] : Sparse P → Sparse P → Sparse P
  | [], ys => ys
  | (j, c) :: xs, ys => insert j c (add xs ys)

theorem values_add {P : Type*} [DecidableEq P] (xs ys : Sparse P) :
    values (add xs ys) = values xs + values ys := by
  induction xs with
  | nil => simp [add, values]
  | cons item xs ih =>
      obtain ⟨j, c⟩ := item
      simp only [add, values_insert, values, ih, add_assoc]

def action (n : Nat) (p : PauliString) : Sparse (Fin (2 ^ n)) → Sparse (Fin (2 ^ n))
  | [] => []
  | (j, c) :: xs =>
      insert (ExactPauliAction.signed n p j).1 ((ExactPauliAction.signed n p j).2 * c)
        (action n p xs)

theorem signed_single (n : Nat) (p : PauliString) (j : Fin (2 ^ n)) (c : GI) :
    exactSigned n p *ᵥ Pi.single j c =
      Pi.single (ExactPauliAction.signed n p j).1 ((ExactPauliAction.signed n p j).2 * c) := by
  rw [Matrix.mulVec_single]
  funext i
  change exactSigned n p i j * c = _
  rw [ExactPauliAction.signed_entry]
  simp [Pi.single_apply, ite_mul]

theorem values_action (n : Nat) (p : PauliString) (xs : Sparse (Fin (2 ^ n))) :
    values (action n p xs) = exactSigned n p *ᵥ values xs := by
  induction xs with
  | nil => simp [action, values]
  | cons item xs ih =>
      obtain ⟨j, c⟩ := item
      simp only [action, values_insert, values, Matrix.mulVec_add, ih, signed_single]

def projector (n : Nat) : List CodeOper → Fin (2 ^ n) → Sparse (Fin (2 ^ n))
  | [], j => [(j, 1)]
  | op :: ops, j =>
      let previous := projector n ops j
      add previous (action n (denseOper n op) previous)

theorem values_projector (n : Nat) (ops : List CodeOper) (j : Fin (2 ^ n)) :
    values (projector n ops j) = exactProjectorSum n ops *ᵥ Pi.single j 1 := by
  induction ops with
  | nil => simp only [projector, values, add_zero, exactProjectorSum, Matrix.one_mulVec]
  | cons op ops ih =>
      simp only [projector, values_add, values_action, ih, exactProjectorSum,
        ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]

variable {code : CodeBlock}

def check (e : ExactCodeEncoder.Certificate code) : Bool :=
  decide (∀ j i : Fin (2 ^ code.n),
    ((2 ^ code.stabs.length : Nat) •
      (exactOrbit e.witness.address * (exactOrbit e.witness.address).transpose)) i j =
      e.witness.orbitCount • values (projector code.n code.stabs j) i)

/-- Acceptance proves the original exact matrix equality, not a relaxed sparse substitute. -/
theorem check_sound (e : ExactCodeEncoder.Certificate code) (h : check e = true) :
    EncodingCompleteness.check e = true := by
  have hf := of_decide_eq_true h
  apply decide_eq_true
  funext i j
  simpa only [values_projector, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply]
    using! hf j i

def ofCheck (e : ExactCodeEncoder.Certificate code) (h : check e = true) :
    EncodingCompleteness.Certificate code := ⟨e, check_sound e h⟩

#verify_clean values_insert
#verify_clean values_add
#verify_clean signed_single
#verify_clean values_action
#verify_clean values_projector
#verify_clean check_sound

end FormalRV.Compile.FastEncodingCompleteness
