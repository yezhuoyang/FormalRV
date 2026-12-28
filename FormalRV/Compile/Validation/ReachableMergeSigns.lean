import FormalRV.QEC.Semantics.CanonicalSurgery
import FormalRV.Verifier.ProofGate

/-!
# Signed merged checks on reachable merge branches

This module studies signed merged checks (`checks`) on the actual ideal merge branches. Every signed
check and their product fix the branch (`checks_fixed`, `product_fixed`), and impossible decoded
outcomes remain zero branches: a reachable nonzero branch cannot satisfy a dependency with scalar
phase other than +1 (`bad_dependency_zero`, `extracted_bad_dependency_zero`). This is separate from
the binary rank calculation, which cannot detect a bad sign.
-/

namespace FormalRV.Compile.ReachableMergeSigns

open Matrix FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Parent signs are retained; each new check receives its own decoded syndrome sign. -/
noncomputable def checks (parents : List (Matrix D D ℂ)) (P : Matrix D D ℂ)
    (connection bare : Bool) : List (Matrix (D × Fin 2) (D × Fin 2) ℂ) :=
  (parents.map fun S ↦ S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ++
    [sgn connection • (P ⊗ₖ X1), sgn bare • ((1 : Matrix D D ℂ) ⊗ₖ X1)]

private theorem signed_projector_fixed (P ρ : Matrix D D ℂ) (hP : P * P = 1) (b : Bool) :
    (sgn b • P) * (projHalf P b * ρ * projHalf P b) =
      projHalf P b * ρ * projHalf P b := by
  rw [Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projHalf_eigen hP,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, sgn_mul_self, one_smul]

theorem checks_fixed (parents : List (Matrix D D ℂ)) (P ρ : Matrix D D ℂ)
    (hP : P * P = 1)
    (hp : ∀ S ∈ parents, S * ρ = ρ ∧ ρ * S = ρ ∧ S * P = P * S)
    (connection bare : Bool) :
    ∀ S ∈ checks parents P connection bare,
      S * mergeBranch P ρ connection bare = mergeBranch P ρ connection bare := by
  intro S hS
  rcases List.mem_append.mp hS with ho | hn
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ho
    have ht := source_branch_stabilized P T ρ connection
      (hp T hT).1 (hp T hT).2.1 (hp T hT).2.2
    rw [mergeBranch_eq]
    cases bare <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mul_zero,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ht.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [mergeBranch_eq]
      cases bare with
      | true => simp
      | false =>
          simp only [Bool.false_eq_true, ite_false, Matrix.smul_mul,
            ← Matrix.mul_kronecker_mul, X_mul_plus]
          rw [← Matrix.smul_kronecker, ← Matrix.smul_mul,
            signed_projector_fixed P ρ hP connection]
    · rw [mergeBranch_eq]
      cases bare <;> simp [← Matrix.mul_kronecker_mul, X_mul_plus]

theorem product_fixed (parents : List (Matrix D D ℂ)) (P ρ : Matrix D D ℂ)
    (hP : P * P = 1)
    (hp : ∀ S ∈ parents, S * ρ = ρ ∧ ρ * S = ρ ∧ S * P = P * S)
    (connection bare : Bool) (selected : List (Matrix (D × Fin 2) (D × Fin 2) ℂ))
    (hs : ∀ S ∈ selected, S ∈ checks parents P connection bare) :
    selected.prod * mergeBranch P ρ connection bare = mergeBranch P ρ connection bare := by
  induction selected with
  | nil => simp
  | cons S rest ih =>
      rw [List.prod_cons, Matrix.mul_assoc,
        ih (fun T hT ↦ hs T (List.mem_cons_of_mem S hT)),
        checks_fixed parents P ρ hP hp connection bare S (hs S List.mem_cons_self)]

/-- A wrong dependency sign proves the branch is zero; it never licenses dropping a nonzero path. -/
theorem bad_dependency_zero (parents : List (Matrix D D ℂ)) (P ρ : Matrix D D ℂ)
    (hP : P * P = 1)
    (hp : ∀ S ∈ parents, S * ρ = ρ ∧ ρ * S = ρ ∧ S * P = P * S)
    (connection bare : Bool) (selected : List (Matrix (D × Fin 2) (D × Fin 2) ℂ))
    (hs : ∀ S ∈ selected, S ∈ checks parents P connection bare)
    (phase : ℂ) (hne : phase ≠ 1) (hphase : selected.prod = phase • 1) :
    mergeBranch P ρ connection bare = 0 := by
  have h := product_fixed parents P ρ hP hp connection bare selected hs
  rw [hphase, Matrix.smul_mul, Matrix.one_mul] at h
  ext i j
  have he : phase * mergeBranch P ρ connection bare i j =
      mergeBranch P ρ connection bare i j := congrFun (congrFun h i) j
  have hz : (phase - 1) * mergeBranch P ρ connection bare i j = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem extracted_bad_dependency_zero (parents : List (Matrix D D ℂ)) (P ρ : Matrix D D ℂ)
    (hP : P * P = 1) (hherm : P.conjTranspose = P)
    (hp : ∀ S ∈ parents, S * ρ = ρ ∧ ρ * S = ρ ∧ S * P = P * S)
    (connection bare : Bool) (selected : List (Matrix (D × Fin 2) (D × Fin 2) ℂ))
    (hs : ∀ S ∈ selected, S ∈ checks parents P connection bare)
    (phase : ℂ) (hne : phase ≠ 1) (hphase : selected.prod = phase • 1) :
    extractedMergeBranch P ρ connection bare = 0 := by
  rw [extractedMergeBranch_eq P ρ hherm]
  exact bad_dependency_zero parents P ρ hP hp connection bare selected hs phase hne hphase

#verify_clean checks_fixed
#verify_clean product_fixed
#verify_clean bad_dependency_zero
#verify_clean extracted_bad_dependency_zero

end FormalRV.Compile.ReachableMergeSigns
