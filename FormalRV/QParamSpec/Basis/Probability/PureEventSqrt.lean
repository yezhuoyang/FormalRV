import FormalRV.QParamSpec.Basis.Probability.PureEventDistance

/-!
# Square-root forms of the pure-state event bounds

This module gives square-root forms of the event bounds of `PureEventDistance`. `born_event_sub_sq_le`
bounds the change of an event's probability by the vector distance; a success bound obtained that way is
additive (`|ΔP| ≤ ‖ψ − φ‖`). The root of the event's mass is itself Lipschitz with constant one
(`sqrt_event_sub_le`: the triangle inequality of the Euclidean norm restricted to the event, from
`sum_re_inner_sq_le` and `sqrt_sum_normSq_le_add`), which gives the stronger `√P_ψ ≥ √P_φ − ‖ψ − φ‖`
and needs no normalisation of either vector. `sqrt_branch_event_sub_le` is the same statement for a
family of branch vectors with an event on the branch keys (a measured register's record), and
`sqrt_born_event_isometry_sub_le` the sibling of `born_event_isometry_sub_sq_le` under a shared isometry.
`trace_mul_conjTranspose_re` reads the trace of `|v⟩⟨v|` as the squared norm of `v`. No trace-distance
semantics or output distribution is introduced here.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPureEventDistance

open scoped BigOperators

/-- Cauchy–Schwarz for the real inner product of two complex families on a finite set. -/
theorem sum_re_inner_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    (∑ i ∈ s, ((f i).re * (g i).re + (f i).im * (g i).im)) ^ 2 ≤
      (∑ i ∈ s, Complex.normSq (f i)) * ∑ i ∈ s, Complex.normSq (g i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s.disjSum s)
    (Sum.elim (fun i ↦ (f i).re) (fun i ↦ (f i).im))
    (Sum.elim (fun i ↦ (g i).re) (fun i ↦ (g i).im))
  simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Complex.normSq_apply,
    Finset.sum_add_distrib, pow_two] using! h

/-- The triangle inequality of the Euclidean norm, on the roots of finite sums of squared
moduli. -/
theorem sqrt_sum_normSq_le_add {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, Complex.normSq (f i)) ≤
      Real.sqrt (∑ i ∈ s, Complex.normSq (g i)) +
        Real.sqrt (∑ i ∈ s, Complex.normSq (f i - g i)) := by
  set A := ∑ i ∈ s, Complex.normSq (g i) with hAdef
  set B := ∑ i ∈ s, Complex.normSq (f i - g i) with hBdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hdot := sum_re_inner_sq_le s g (fun i ↦ f i - g i)
  have hexp : ∑ i ∈ s, Complex.normSq (f i) = A + B +
      2 * ∑ i ∈ s, ((g i).re * (f i - g i).re + (g i).im * (f i - g i).im) := by
    rw [hAdef, hBdef, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hle : ∑ i ∈ s, ((g i).re * (f i - g i).re + (g i).im * (f i - g i).im) ≤
      Real.sqrt A * Real.sqrt B := by
    have h := Real.abs_le_sqrt hdot
    rw [Real.sqrt_mul hA] at h
    exact (le_abs_self _).trans h
  rw [hexp]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hB
  nlinarith

/-- **The root of an event's mass is Lipschitz in the vector.** For two complex families on a
finite set `s` and an event inside it, the root of the event's mass under `g` exceeds the root
of its mass under `f` by at most the root of the squared distance on all of `s`. No
normalisation is used. -/
theorem sqrt_event_sub_le {ι : Type*} (event s : Finset ι) (h : event ⊆ s)
    (f g : ι → ℂ) :
    Real.sqrt (∑ i ∈ event, Complex.normSq (g i)) -
        Real.sqrt (∑ i ∈ s, Complex.normSq (f i - g i)) ≤
      Real.sqrt (∑ i ∈ event, Complex.normSq (f i)) := by
  have h1 := sqrt_sum_normSq_le_add event g f
  have h2 : Real.sqrt (∑ i ∈ event, Complex.normSq (g i - f i)) ≤
      Real.sqrt (∑ i ∈ s, Complex.normSq (f i - g i)) := by
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_congr rfl fun i _ ↦ show Complex.normSq (g i - f i) =
      Complex.normSq (f i - g i) by rw [← Complex.normSq_neg, neg_sub]]
    exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- **The same for branch vectors.** A family of column vectors `ψ k`, `φ k` indexed by the
keys `k` of a finite set, with an event on the keys: the root of the good keys' mass under `φ`
exceeds that under `ψ` by at most the root of the total squared distance over all keys. -/
theorem sqrt_branch_event_sub_le {κ : Type*} {n : Nat} (keys : Finset κ) (good : κ → Prop)
    [DecidablePred good] (ψ φ : κ → Matrix (Fin n) (Fin 1) ℂ) :
    Real.sqrt (∑ k ∈ keys, if good k then ∑ i, Complex.normSq (φ k i 0) else 0) -
        Real.sqrt (∑ k ∈ keys, ∑ i, Complex.normSq (ψ k i 0 - φ k i 0)) ≤
      Real.sqrt (∑ k ∈ keys, if good k then ∑ i, Complex.normSq (ψ k i 0) else 0) := by
  classical
  have hev : ∀ ξ : κ → Matrix (Fin n) (Fin 1) ℂ,
      (∑ k ∈ keys, if good k then ∑ i, Complex.normSq (ξ k i 0) else 0) =
        ∑ p ∈ (keys.filter good) ×ˢ (Finset.univ : Finset (Fin n)),
          Complex.normSq (ξ p.1 p.2 0) := by
    intro ξ
    rw [Finset.sum_product, Finset.sum_filter]
  have hall : (∑ k ∈ keys, ∑ i, Complex.normSq (ψ k i 0 - φ k i 0)) =
      ∑ p ∈ keys ×ˢ (Finset.univ : Finset (Fin n)),
        Complex.normSq (ψ p.1 p.2 0 - φ p.1 p.2 0) := by
    rw [Finset.sum_product]
  rw [hev ψ, hev φ, hall]
  exact sqrt_event_sub_le _ _
    (Finset.product_subset_product_left (Finset.filter_subset good keys))
    (fun p ↦ ψ p.1 p.2 0) (fun p ↦ φ p.1 p.2 0)

/-- **The square-root sibling of `born_event_isometry_sub_sq_le`.** Under a shared isometry
the root of an event's mass moves by at most the distance of the two vectors before the
isometry. Unlike the squared form it needs no normalisation, and it loses no square root. -/
theorem sqrt_born_event_isometry_sub_le {m n : Nat} (event : Finset (Fin m))
    (U : Matrix (Fin m) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin n) (Fin 1) ℂ) :
    Real.sqrt (∑ i ∈ event, Complex.normSq ((U * φ) i 0)) -
        Real.sqrt (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤
      Real.sqrt (∑ i ∈ event, Complex.normSq ((U * ψ) i 0)) := by
  have hd : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) = ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  rw [← hd]
  exact sqrt_event_sub_le event Finset.univ (Finset.subset_univ _)
    (fun i ↦ (U * ψ) i 0) (fun i ↦ (U * φ) i 0)

/-- The trace of the density matrix of a column vector is the vector's squared norm. -/
theorem trace_mul_conjTranspose_re {n : Nat} (v : Matrix (Fin n) (Fin 1) ℂ) :
    (Matrix.trace (v * v.conjTranspose)).re = ∑ i, Complex.normSq (v i 0) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

#verify_clean sum_re_inner_sq_le
#verify_clean sqrt_sum_normSq_le_add
#verify_clean sqrt_event_sub_le
#verify_clean sqrt_branch_event_sub_le
#verify_clean sqrt_born_event_isometry_sub_le
#verify_clean trace_mul_conjTranspose_re

end FormalRV.QParamSpec.BasisPureEventDistance
