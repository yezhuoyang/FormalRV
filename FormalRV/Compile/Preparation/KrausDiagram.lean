import FormalRV.Compile.Preparation.PreparationTrace
import Mathlib.Data.Matrix.Basis

/-!
# Finite preparation diagrams on projected matrix units

This module defines finite preparation diagrams with arbitrary Kraus-family sizes. A `Certificate`
for two Kraus families and a projection `J` holds equality on the projected matrix units of the maps
`linear` and `restricted`, which gives equality on every operator supported by the projection
(`Certificate.linear_eq`, `Certificate.correct`); `of_equivalent` builds one from equivalent
families. This admits physical encoded carriers with more discarded basis values than their logical
source register. The certificate contains finitely many explicit matrix equations, not a
channel-equality axiom.
-/

namespace FormalRV.Compile.KrausDiagram

open ObservedPreparationExecution
open scoped BigOperators

variable {P L : Type*} [Fintype P] [DecidableEq P]

noncomputable def linear (a : Kraus P L) : Matrix P P ℂ →ₗ[ℂ] Matrix L L ℂ where
  toFun := a.run
  map_add' ρ σ := by
    simp only [Kraus.run, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r ρ := by
    simp only [Kraus.run, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    rfl

noncomputable def restricted (a : Kraus P L) (J : Matrix P P ℂ) :
    Matrix P P ℂ →ₗ[ℂ] Matrix L L ℂ where
  toFun ρ := a.run (J * ρ * J.conjTranspose)
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    exact (linear a).map_add _ _
  map_smul' r ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    exact (linear a).map_smul r _

structure Certificate (a b : Kraus P L) (J : Matrix P P ℂ) where
  basis : ∀ i j : P,
    a.run (J * Matrix.single i j 1 * J.conjTranspose) =
      b.run (J * Matrix.single i j 1 * J.conjTranspose)

theorem Certificate.linear_eq {a b : Kraus P L} {J : Matrix P P ℂ}
    (c : Certificate a b J) : restricted a J = restricted b J := by
  apply LinearMap.ext
  intro ρ
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsingle : Matrix.single i j (ρ i j) = (ρ i j) • Matrix.single i j (1 : ℂ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul]
  exact congrArg (fun M ↦ (ρ i j) • M) (c.basis i j)

theorem Certificate.correct {a b : Kraus P L} {J : Matrix P P ℂ}
    (c : Certificate a b J) (ρ : Matrix P P ℂ) (hρ : J * ρ * J.conjTranspose = ρ) :
    a.run ρ = b.run ρ := by
  have h := DFunLike.congr_fun c.linear_eq ρ
  change a.run (J * ρ * J.conjTranspose) = b.run (J * ρ * J.conjTranspose) at h
  simpa only [hρ] using h

theorem of_equivalent [Fintype L] {a b : Kraus P L} (c : a.Equivalent b) (J : Matrix P P ℂ) :
    Certificate a b J :=
  ⟨fun _ _ ↦ c.correct _⟩

#verify_clean Certificate.linear_eq
#verify_clean Certificate.correct
#verify_clean of_equivalent

end FormalRV.Compile.KrausDiagram


