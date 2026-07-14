/-
  FormalRV.Shor.CFS.EHEventStability — a GENERIC finite-dimensional measurement/event-probability stability
  lemma (reusable, NOT CFS-specific).

  For sub-normalized finite vectors `ψ φ : Fin D → ℂ` and ANY event set `E : Finset (Fin D)`, if the two
  states are `η`-close in `ℓ²` (`∑ ‖ψ i − φ i‖² ≤ η`), then their good-event Born probabilities differ by at
  most `2√η`:
    `∑_{i∈E} ‖φ i‖² ≥ ∑_{i∈E} ‖ψ i‖² − 2·√η`   (`eventProb_stable`).
  Proof = per-coordinate reverse triangle (`‖a‖²−‖b‖² ≤ ‖a−b‖·(‖a‖+‖b‖)`) + Cauchy–Schwarz over `E`
  (`Finset.sum_mul_sq_le_sq_mul_sq`) + `(‖a‖+‖b‖)² ≤ 2(‖a‖²+‖b‖²)` + normalisation.  An `overlap`-form
  corollary (`eventProb_stable_of_overlap`) trades `η = 2δ` for `1 − Re⟪ψ,φ⟫ ≤ δ` (Fuchs–van de Graaf shape).

  This is the projection/nonexpansiveness fact underlying "state fidelity ⇒ measurement stability"; the constant
  `2` is honestly derived (Cauchy–Schwarz), NOT the paper's multiplicative `(1−pDeviant)` form.
  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.EventStability

open scoped BigOperators

/-- The Born probability of the event `E` for a finite state `ψ` (`∑` of `‖ψ i‖²` over `i ∈ E`). -/
noncomputable def eventProb {D : ℕ} (E : Finset (Fin D)) (ψ : Fin D → ℂ) : ℝ :=
  ∑ i ∈ E, Complex.normSq (ψ i)

theorem eventProb_nonneg {D : ℕ} (E : Finset (Fin D)) (ψ : Fin D → ℂ) : 0 ≤ eventProb E ψ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- **★★★ GENERIC EVENT-PROBABILITY STABILITY.**  For sub-normalised `ψ φ` (`∑‖ψ‖² ≤ 1`, `∑‖φ‖² ≤ 1`) that are
    `η`-close in `ℓ²`, the good-event probability degrades by at most `2√η`.  Fully proved (Cauchy–Schwarz +
    reverse triangle); the constant `2` is honest, not the paper's `(1−pDeviant)`. -/
theorem eventProb_stable {D : ℕ} (E : Finset (Fin D)) (ψ φ : Fin D → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hψ : ∑ i, Complex.normSq (ψ i) ≤ 1) (hφ : ∑ i, Complex.normSq (φ i) ≤ 1)
    (hdist : ∑ i, Complex.normSq (ψ i - φ i) ≤ η) :
    eventProb E ψ - 2 * Real.sqrt η ≤ eventProb E φ := by
  have habs : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => Complex.normSq_eq_norm_sq z
  -- per-coordinate: ‖ψ i‖² − ‖φ i‖² ≤ ‖ψ i − φ i‖·(‖ψ i‖ + ‖φ i‖)
  have hcross : ∀ i, Complex.normSq (ψ i) - Complex.normSq (φ i)
      ≤ ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖) := by
    intro i
    rw [habs (ψ i), habs (φ i)]
    have hrt : |‖ψ i‖ - ‖φ i‖| ≤ ‖ψ i - φ i‖ := abs_norm_sub_norm_le (ψ i) (φ i)
    have hsum_nn : (0 : ℝ) ≤ ‖ψ i‖ + ‖φ i‖ := by positivity
    calc ‖ψ i‖ ^ 2 - ‖φ i‖ ^ 2
        = (‖ψ i‖ - ‖φ i‖) * (‖ψ i‖ + ‖φ i‖) := by ring
      _ ≤ |‖ψ i‖ - ‖φ i‖| * (‖ψ i‖ + ‖φ i‖) := mul_le_mul_of_nonneg_right (le_abs_self _) hsum_nn
      _ ≤ ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖) := mul_le_mul_of_nonneg_right hrt hsum_nn
  -- p − q ≤ ∑_{i∈E} c i · (a i + b i)
  have hpq : eventProb E ψ - eventProb E φ ≤ ∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖) := by
    unfold eventProb
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => hcross i)
  -- Cauchy–Schwarz over E
  have hCS : (∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖)) ^ 2
      ≤ (∑ i ∈ E, ‖ψ i - φ i‖ ^ 2) * (∑ i ∈ E, (‖ψ i‖ + ‖φ i‖) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq E (fun i => ‖ψ i - φ i‖) (fun i => ‖ψ i‖ + ‖φ i‖)
  -- factor 1: ∑_{i∈E} c i² ≤ η
  have hc2 : ∑ i ∈ E, ‖ψ i - φ i‖ ^ 2 ≤ η := by
    calc ∑ i ∈ E, ‖ψ i - φ i‖ ^ 2
        = ∑ i ∈ E, Complex.normSq (ψ i - φ i) := by simp_rw [← habs]
      _ ≤ ∑ i, Complex.normSq (ψ i - φ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            (fun i _ _ => Complex.normSq_nonneg _)
      _ ≤ η := hdist
  -- factor 2: ∑_{i∈E} (a i + b i)² ≤ 4
  have hd2 : ∑ i ∈ E, (‖ψ i‖ + ‖φ i‖) ^ 2 ≤ 4 := by
    have hstep : ∀ i, (‖ψ i‖ + ‖φ i‖) ^ 2 ≤ 2 * (Complex.normSq (ψ i) + Complex.normSq (φ i)) := by
      intro i; rw [habs (ψ i), habs (φ i)]; nlinarith [sq_nonneg (‖ψ i‖ - ‖φ i‖)]
    calc ∑ i ∈ E, (‖ψ i‖ + ‖φ i‖) ^ 2
        ≤ ∑ i ∈ E, 2 * (Complex.normSq (ψ i) + Complex.normSq (φ i)) :=
          Finset.sum_le_sum (fun i _ => hstep i)
      _ ≤ ∑ i, 2 * (Complex.normSq (ψ i) + Complex.normSq (φ i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun i _ _ => by
            have h1 := Complex.normSq_nonneg (ψ i); have h2 := Complex.normSq_nonneg (φ i); linarith)
      _ = 2 * (∑ i, Complex.normSq (ψ i)) + 2 * (∑ i, Complex.normSq (φ i)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ 4 := by linarith
  -- ∑ c·d ≤ 2√η
  have hsum_nn : 0 ≤ ∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (by positivity))
  have hprod : (∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖)) ^ 2 ≤ 4 * η := by
    calc (∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖)) ^ 2
        ≤ (∑ i ∈ E, ‖ψ i - φ i‖ ^ 2) * (∑ i ∈ E, (‖ψ i‖ + ‖φ i‖) ^ 2) := hCS
      _ ≤ η * 4 := mul_le_mul hc2 hd2 (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hη
      _ = 4 * η := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hle : ∑ i ∈ E, ‖ψ i - φ i‖ * (‖ψ i‖ + ‖φ i‖) ≤ 2 * Real.sqrt η := by
    have h4 := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h4
    exact h4
  linarith [le_trans hpq hle]

/-- **Overlap form (Fuchs–van de Graaf shape).**  For NORMALISED `ψ φ` with overlap deficit
    `1 − Re⟪ψ,φ⟫ ≤ δ`, the good-event probability degrades by at most `2·√(2δ)`. -/
theorem eventProb_stable_of_overlap {D : ℕ} (E : Finset (Fin D)) (ψ φ : Fin D → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) (hφ : ∑ i, Complex.normSq (φ i) = 1)
    (hov : 1 - ∑ i, (starRingEnd ℂ (ψ i) * φ i).re ≤ δ) :
    eventProb E ψ - 2 * Real.sqrt (2 * δ) ≤ eventProb E φ := by
  have hexp : ∀ i, Complex.normSq (ψ i - φ i)
      = Complex.normSq (ψ i) + Complex.normSq (φ i) - 2 * (starRingEnd ℂ (ψ i) * φ i).re := by
    intro i
    rw [Complex.normSq_sub]
    have hcomm : (ψ i * (starRingEnd ℂ) (φ i)).re = (starRingEnd ℂ (ψ i) * φ i).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hcomm]
  have hdist : ∑ i, Complex.normSq (ψ i - φ i) ≤ 2 * δ := by
    have key : ∑ i, Complex.normSq (ψ i - φ i)
        = (∑ i, Complex.normSq (ψ i)) + (∑ i, Complex.normSq (φ i))
          - 2 * ∑ i, (starRingEnd ℂ (ψ i) * φ i).re := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => hexp i)
    rw [key, hψ, hφ]; linarith
  exact eventProb_stable E ψ φ (2 * δ) (by positivity) (le_of_eq hψ) (le_of_eq hφ) hdist

#verify_clean eventProb_nonneg
#verify_clean eventProb_stable
#verify_clean eventProb_stable_of_overlap

end FormalRV.CFS.EventStability
