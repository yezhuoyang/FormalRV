import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
# Points of a curve with given coordinates

For a curve `y² = x³ + a₄x + a₆` over a field of characteristic neither `2` nor `3`: at most two
points have a given `x`, at most three a given `y`, and at most four pairs of points have given
differences of coordinates, the `x` difference nonzero (arXiv:2609.05625v1, "Approximate in-place
multiplication and division": the pair's `x₂` is a root of a quartic).
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Polynomial Finset
open scoped Classical

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Elements that are roots of a nonzero polynomial are at most its degree.** -/
theorem card_le_of_roots {P : F[X]} (hP : P ≠ 0) {s : Finset F} (hs : ∀ x ∈ s, P.eval x = 0) :
    s.card ≤ P.natDegree :=
  (card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hs x hx))).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' P))

variable [Fintype F] (W : WeierstrassCurve.Affine F)

/-- The affine points of the curve, as pairs of coordinates. -/
noncomputable def curvePts : Finset (F × F) := univ.filter (fun q ↦ W.Equation q.1 q.2)

theorem mem_curvePts {W : WeierstrassCurve.Affine F} {q : F × F} :
    q ∈ curvePts W ↔ W.Equation q.1 q.2 := by
  simp [curvePts]

/-- **At most two points have a given `x`.** -/
theorem card_pts_x (c : F) : ((curvePts W).filter (fun q ↦ q.1 = c)).card ≤ 2 := by
  rcases ((curvePts W).filter (fun q ↦ q.1 = c)).eq_empty_or_nonempty with h | ⟨q0, hq0⟩
  · rw [h]; simp
  · refine (card_le_card (t := {q0, (q0.1, -q0.2 - W.a₁ * q0.1 - W.a₃)}) fun q hq ↦ ?_).trans
      card_le_two
    simp only [mem_filter, mem_curvePts] at hq hq0
    rw [WeierstrassCurve.Affine.equation_iff] at hq hq0
    have hx : q.1 = q0.1 := hq.2.trans hq0.2.symm
    have e1 := hq.1
    rw [hx] at e1
    have hy : (q.2 - q0.2) * (q.2 + q0.2 + W.a₁ * q0.1 + W.a₃) = 0 := by
      linear_combination e1 - hq0.1
    simp only [mem_insert, mem_singleton]
    rcases mul_eq_zero.mp hy with h | h
    · left; exact Prod.ext hx (sub_eq_zero.mp h)
    · right; exact Prod.ext hx (by linear_combination h)

/-- **At most three points have a given `y`**, on a curve with `a₁ = a₂ = a₃ = 0`. -/
theorem card_pts_y (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (c : F) :
    ((curvePts W).filter (fun q ↦ q.2 = c)).card ≤ 3 := by
  set P : F[X] := X ^ 3 + C W.a₄ * X + C (W.a₆ - c ^ 2) with hP
  have hdeg' : P.natDegree = 3 := by rw [hP]; compute_degree!
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hdeg : P.natDegree ≤ 3 := hdeg'.le
  have hinj : Set.InjOn Prod.fst ((curvePts W).filter (fun q ↦ q.2 = c) : Set (F × F)) := by
    intro a ha b hb h
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext h (ha.2.trans hb.2.symm)
  rw [← card_image_of_injOn hinj]
  refine (card_le_of_roots hP0 fun x hx ↦ ?_).trans hdeg
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  simp only [mem_filter, mem_curvePts, WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃] at hq
  simp only [hP, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  rw [← hq.2]
  linear_combination -hq.1

/-- **At most four pairs of points have given differences of coordinates**, the `x` difference
nonzero, on a curve with `a₁ = a₂ = a₃ = 0` over a field of characteristic neither `2` nor `3`:
`x₂` is a root of a quartic when the `y` difference is nonzero (`2v·y₂` is a quadratic in `x₂`),
of a quadratic otherwise, with two points for each. -/
theorem card_pairs_diff (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) {u : F} (hu : u ≠ 0) (v : F) :
    ((curvePts W ×ˢ curvePts W).filter
      (fun qq ↦ qq.1.1 - qq.2.1 = u ∧ qq.1.2 - qq.2.2 = v)).card ≤ 4 := by
  -- `2v·y₂ = L(x₂)` on every such pair
  have key : ∀ qq ∈ (curvePts W ×ˢ curvePts W).filter
      (fun qq ↦ qq.1.1 - qq.2.1 = u ∧ qq.1.2 - qq.2.2 = v),
      2 * v * qq.2.2 = 3 * u * qq.2.1 ^ 2 + 3 * u ^ 2 * qq.2.1 + (u ^ 3 + W.a₄ * u - v ^ 2) ∧
        qq.2.2 ^ 2 = qq.2.1 ^ 3 + W.a₄ * qq.2.1 + W.a₆ ∧
        qq.1 = (qq.2.1 + u, qq.2.2 + v) := by
    intro qq hqq
    simp only [mem_filter, mem_product, mem_curvePts, WeierstrassCurve.Affine.equation_iff,
      ha₁, ha₂, ha₃] at hqq
    obtain ⟨⟨e1, e2⟩, hx, hy⟩ := hqq
    have h1 : qq.1.1 = qq.2.1 + u := by linear_combination hx
    have h2' : qq.1.2 = qq.2.2 + v := by linear_combination hy
    rw [h1, h2'] at e1
    refine ⟨by linear_combination e1 - e2, by linear_combination e2, Prod.ext h1 h2'⟩
  by_cases hv : v = 0
  · -- `x₂` a root of a quadratic, two points each
    subst hv
    set P : F[X] := C (3 * u) * X ^ 2 + C (3 * u ^ 2) * X + C (u ^ 3 + W.a₄ * u - 0 ^ 2) with hP
    have hdeg' : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hdeg : P.natDegree ≤ 2 := hdeg'.le
    set R := ((curvePts W ×ˢ curvePts W).filter
      (fun qq ↦ qq.1.1 - qq.2.1 = u ∧ qq.1.2 - qq.2.2 = 0)).image (fun qq ↦ qq.2.1) with hR
    have hRc : R.card ≤ 2 := by
      refine (card_le_of_roots hP0 fun x hx ↦ ?_).trans hdeg
      obtain ⟨qq, hqq, rfl⟩ := mem_image.mp hx
      have := (key qq hqq).1
      simp only [hP, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination -this
    have hinj : Set.InjOn (fun qq : (F × F) × (F × F) ↦ qq.2) ((curvePts W ×ˢ curvePts W).filter
        (fun qq ↦ qq.1.1 - qq.2.1 = u ∧ qq.1.2 - qq.2.2 = 0) : Set ((F × F) × (F × F))) := by
      intro a ha b hb h
      have ea := (key a ha).2.2
      have eb := (key b hb).2.2
      simp only at h
      exact Prod.ext (by rw [ea, eb, h]) h
    rw [← card_image_of_injOn hinj]
    refine (card_le_card (t := R.biUnion (fun x ↦ (curvePts W).filter (fun q ↦ q.1 = x)))
      fun q hq ↦ ?_).trans (card_biUnion_le.trans ?_)
    · obtain ⟨qq, hqq, rfl⟩ := mem_image.mp hq
      simp only [mem_biUnion, mem_filter]
      have hm := (mem_product.mp (mem_filter.mp hqq).1).2
      exact ⟨qq.2.1, mem_image_of_mem _ hqq, hm, rfl⟩
    · calc ∑ x ∈ R, ((curvePts W).filter (fun q ↦ q.1 = x)).card ≤ ∑ _x ∈ R, 2 :=
            sum_le_sum fun x _ ↦ card_pts_x W x
        _ = 2 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
  · -- `x₂` a root of a quartic, the pair determined by it
    set A := 3 * u
    set B := 3 * u ^ 2
    set Cc := u ^ 3 + W.a₄ * u - v ^ 2
    set P : F[X] := C (A ^ 2) * X ^ 4 + C (2 * A * B - 4 * v ^ 2) * X ^ 3 +
      C (B ^ 2 + 2 * A * Cc) * X ^ 2 + C (2 * B * Cc - 4 * v ^ 2 * W.a₄) * X +
      C (Cc ^ 2 - 4 * v ^ 2 * W.a₆) with hP
    have hA : A ≠ 0 := mul_ne_zero h3 hu
    have hdeg' : P.natDegree = 4 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hdeg : P.natDegree ≤ 4 := hdeg'.le
    have hinj : Set.InjOn (fun qq : (F × F) × (F × F) ↦ qq.2.1) ((curvePts W ×ˢ curvePts W).filter
        (fun qq ↦ qq.1.1 - qq.2.1 = u ∧ qq.1.2 - qq.2.2 = v) : Set ((F × F) × (F × F))) := by
      intro a ha b hb h
      obtain ⟨la, -, ea⟩ := key a ha
      obtain ⟨lb, -, eb⟩ := key b hb
      simp only at h
      have h2v : 2 * v ≠ 0 := mul_ne_zero h2 hv
      have hy : a.2.2 = b.2.2 := by
        apply mul_left_cancel₀ h2v
        rw [la, lb, h]
      have hq2 : a.2 = b.2 := Prod.ext h hy
      exact Prod.ext (by rw [ea, eb, hq2]) hq2
    rw [← card_image_of_injOn hinj]
    refine (card_le_of_roots hP0 fun x hx ↦ ?_).trans hdeg
    obtain ⟨qq, hqq, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hc, -⟩ := key qq hqq
    simp only [hP, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination (-(2 * v * qq.2.2) - (3 * u * qq.2.1 ^ 2 + 3 * u ^ 2 * qq.2.1 + Cc)) * hl +
      4 * v ^ 2 * hc

end FormalRV.Audit.IonQ.Failure
