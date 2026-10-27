import FormalRV.Compile.CodeBlock.BlockEncoding

/-!
# Uniform block families of encoders

This module builds a uniform family of `n` copies of a block certificate (`repeated`, over `Space P n`), with
the port action `onPort`. The certificate and port-action laws hold for every block count, including zero
(`repeated_intertwines`, `repeated_isometry`, `repeated_complete`), without enumerating a parameter
valuation or a global dense matrix.
-/

namespace FormalRV.Compile.BlockEncoding

open scoped Matrix Kronecker

def Space (P : Type) : Nat → Type
  | 0 => PUnit
  | n + 1 => P × Space P n

instance spaceFintype (P : Type) [Fintype P] : (n : Nat) → Fintype (Space P n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
      letI := spaceFintype P n
      exact inferInstanceAs (Fintype (P × Space P n))

instance spaceDecidableEq (P : Type) [DecidableEq P] : (n : Nat) → DecidableEq (Space P n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => by
      letI := spaceDecidableEq P n
      exact inferInstanceAs (DecidableEq (P × Space P n))

variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

noncomputable def repeated (c : Certificate P L) :
    (n : Nat) → Certificate (Space P n) (Space L n)
  | 0 => identity PUnit
  | n + 1 => pair c (repeated c n)

/-- A virtual block port, with no assumed physical connectivity. -/
noncomputable def onPort (A : Matrix P P ℂ) :
    (n : Nat) → Fin n → Matrix (Space P n) (Space P n) ℂ
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (A ⊗ₖ (1 : Matrix (Space P n) (Space P n) ℂ))
      (fun j ↦ (1 : Matrix P P ℂ) ⊗ₖ onPort A n j) i

theorem repeated_intertwines (c : Certificate P L) (A : Matrix P P ℂ) (a : Matrix L L ℂ)
    (h : A * c.matrix = c.matrix * a) (n : Nat) (port : Fin n) :
    onPort A n port * (repeated c n).matrix =
      (repeated c n).matrix * onPort a n port := by
  induction n with
  | zero => exact Fin.elim0 port
  | succ n ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) port
      · exact pair_intertwines _ _ _ _ _ _ h (by simp)
      · exact pair_intertwines _ _ _ _ _ _ (by simp) (ih j)

theorem repeated_isometry (c : Certificate P L) (n : Nat) :
    (repeated c n).matrix.conjTranspose * (repeated c n).matrix = 1 :=
  (repeated c n).isometry

theorem repeated_complete (c : Certificate P L) (n : Nat) (v : Space P n → ℂ) :
    (∃ logical, (repeated c n).matrix *ᵥ logical = v) ↔
      ∀ S ∈ (repeated c n).checks, S *ᵥ v = v := (repeated c n).range_iff v

#verify_clean repeated
#verify_clean repeated_intertwines
#verify_clean repeated_isometry
#verify_clean repeated_complete

end FormalRV.Compile.BlockEncoding
