import FormalRV.QParamSpec.Basis.Probability.PureEventSqrt
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance

/-!
# The event bound read through the complement

`born_event_sub_le_twice_sqrt` loses `2√δ` on every event. The loss is the same whether the event is
rare or almost certain, and for a high-probability event most of it is not real: the root of the
*failure* mass is Lipschitz in the vector (`PureEventSqrt.sqrt_event_sub_le`), so a state at
distance `D` from a reference that fails with probability `f` fails with probability at most
`(√f + D)²` (`born_event_ge_compl`). At `f = 0` the loss is `D²`, linear in the squared distance;
the `2√δ` form is the first-order worst case at `f ≈ 1/2`. Both vectors must be normalised, unlike
the root form.

`born_event_ge_compl_two` is the same with the squared distance written `2δ`, as the arithmetic
deviation theorems state it, and `pure_isometry_event_ge_compl` moves it under a shared isometry.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPureEventDistance

open scoped BigOperators

/-- The mass of an event and its complement add up to the whole. -/
theorem sum_event_add_compl {n : Nat} (event : Finset (Fin n)) (r : Fin n → ℝ) :
    (∑ i ∈ event, r i) + ∑ i ∈ eventᶜ, r i = ∑ i, r i :=
  Finset.sum_add_sum_compl event r

/-- **The failure mass of a nearby state.** Two normalised vectors at squared distance at most
`D²`: an event of mass `P` under `φ` has mass at least `1 − (√(1 − P) + D)²` under `ψ`. -/
theorem born_event_ge_compl {n : Nat} (event : Finset (Fin n))
    (ψ φ : Matrix (Fin n) (Fin 1) ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ D ^ 2) :
    1 - (Real.sqrt (1 - ∑ i ∈ event, Complex.normSq (φ i 0)) + D) ^ 2 ≤
      ∑ i ∈ event, Complex.normSq (ψ i 0) := by
  have hcφ : ∑ i ∈ eventᶜ, Complex.normSq (φ i 0) =
      1 - ∑ i ∈ event, Complex.normSq (φ i 0) := by
    have := sum_event_add_compl event (fun i ↦ Complex.normSq (φ i 0))
    linarith
  have hcψ : ∑ i ∈ event, Complex.normSq (ψ i 0) =
      1 - ∑ i ∈ eventᶜ, Complex.normSq (ψ i 0) := by
    have := sum_event_add_compl event (fun i ↦ Complex.normSq (ψ i 0))
    linarith
  have hlip := sqrt_event_sub_le eventᶜ Finset.univ (Finset.subset_univ _)
    (fun i ↦ φ i 0) (fun i ↦ ψ i 0)
  have hdist : Real.sqrt (∑ i, Complex.normSq (φ i 0 - ψ i 0)) ≤ D := by
    refine Real.sqrt_le_iff.mpr ⟨hD, ?_⟩
    rw [Finset.sum_congr rfl fun i _ ↦ show Complex.normSq (φ i 0 - ψ i 0) =
      Complex.normSq (ψ i 0 - φ i 0) by rw [← Complex.normSq_neg, neg_sub]]
    exact hd
  have hQ0 : 0 ≤ ∑ i ∈ eventᶜ, Complex.normSq (ψ i 0) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hroot : Real.sqrt (∑ i ∈ eventᶜ, Complex.normSq (ψ i 0)) ≤
      Real.sqrt (1 - ∑ i ∈ event, Complex.normSq (φ i 0)) + D := by
    rw [← hcφ]
    linarith
  have hsq := Real.sq_sqrt hQ0
  have hs0 := Real.sqrt_nonneg (∑ i ∈ eventᶜ, Complex.normSq (ψ i 0))
  rw [hcψ]
  nlinarith [mul_self_le_mul_self hs0 hroot]

/-- `born_event_ge_compl` with the squared distance written `2δ`. -/
theorem born_event_ge_compl_two {n : Nat} (event : Finset (Fin n))
    (ψ φ : Matrix (Fin n) (Fin 1) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    1 - (Real.sqrt (1 - ∑ i ∈ event, Complex.normSq (φ i 0)) + Real.sqrt (2 * δ)) ^ 2 ≤
      ∑ i ∈ event, Complex.normSq (ψ i 0) :=
  born_event_ge_compl event ψ φ _ (Real.sqrt_nonneg _) hψ hφ
    (by rw [Real.sq_sqrt (by positivity)]; exact hd)

/-- A shared isometry transports `born_event_ge_compl_two`: the two vectors are the ones before
the isometry, the event is read after it. -/
theorem pure_isometry_event_ge_compl (dim : Nat) (event : Finset (Fin (2 ^ dim)))
    (U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    1 - (Real.sqrt (1 - ∑ i ∈ event, Complex.normSq ((U * φ) i 0)) + Real.sqrt (2 * δ)) ^ 2 ≤
      ∑ i ∈ event, Complex.normSq ((U * ψ) i 0) := by
  have hp : (∑ i, Complex.normSq ((U * ψ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hψ]
  have hq : (∑ i, Complex.normSq ((U * φ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hφ]
  have heq : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) =
      ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  exact born_event_ge_compl_two event (U * ψ) (U * φ) δ hδ hp hq (by rw [heq]; exact hd)

/-! ## A distance bound gives no linear count

`born_event_ge_compl` loses `D² + 2D√f`. A *linear* count, failure at most `f + κ·D²` with `κ ≤ 1`,
would drop the cross term `2D√f`. It does not follow from the two facts the deviation theorems give,
the reference's failure and the squared distance: the deviation can point along the failure
direction. `pair_masses` computes the masses and the distance of two real unit vectors of `ℂ²`, so a
point of the unit circle per vector is a counterexample, checked by arithmetic. -/

/-- The vector `(a, b)` of `ℂ²`. -/
def pairVec (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℂ := fun i _ ↦ if i = 0 then (a : ℂ) else (b : ℂ)

/-- **Masses and distance of two real vectors of `ℂ²`**: the event `{0}` has mass `a²`, the
whole space `a² + b²`, and the squared distance is `(a' − a)² + (b' − b)²`. -/
theorem pair_masses (a b a' b' : ℝ) :
    (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (pairVec a b i 0)) = a ^ 2 ∧
      (∑ i, Complex.normSq (pairVec a b i 0)) = a ^ 2 + b ^ 2 ∧
      (∑ i, Complex.normSq (pairVec a' b' i 0 - pairVec a b i 0)) = (a' - a) ^ 2 +
      (b' - b) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pairVec, Fin.sum_univ_two, Complex.normSq_ofReal, ← Complex.ofReal_sub, sq]

/-- **A distance bound and a failure value give no linear count**: two unit vectors whose event
masses are given rationals, at a given squared distance. The failure `1 − a'²` of the second exceeds
the first's failure `1 − a²` plus `κ` times the squared distance whenever the stated inequality
holds, though `born_event_ge_compl` bounds it by `(√(1 − a²) + D)²`. -/
theorem no_linear_count (a b a' b' κ : ℝ) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : a' ^ 2 + b' ^ 2 = 1)
    (hgap : 1 - a ^ 2 + κ * ((a' - a) ^ 2 + (b' - b) ^ 2) < 1 - a' ^ 2) :
    ∃ ψ φ : Matrix (Fin 2) (Fin 1) ℂ,
      (∑ i, Complex.normSq (ψ i 0)) = 1 ∧ (∑ i, Complex.normSq (φ i 0)) = 1 ∧
      (∑ i, Complex.normSq (ψ i 0 - φ i 0)) = (a' - a) ^ 2 + (b' - b) ^ 2 ∧
      1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0)) = 1 - a ^ 2 ∧
      (1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0))) +
          κ * (∑ i, Complex.normSq (ψ i 0 - φ i 0)) <
        1 - ∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (ψ i 0) := by
  obtain ⟨e, n, -⟩ := pair_masses a b a' b'
  obtain ⟨e', n', d⟩ := pair_masses a' b' a b
  refine ⟨pairVec a' b', pairVec a b, by rw [n', h2], by rw [n, h1], ?_, by rw [e], ?_⟩
  · rw [(pair_masses a b a' b').2.2]
  · rw [e, e', (pair_masses a b a' b').2.2]
    exact hgap

#verify_clean born_event_ge_compl
#verify_clean born_event_ge_compl_two
#verify_clean pure_isometry_event_ge_compl
#verify_clean pair_masses
#verify_clean no_linear_count

end FormalRV.QParamSpec.BasisPureEventDistance
