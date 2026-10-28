import Mathlib.Analysis.CStarAlgebra.Matrix
import FormalRV.Core.ApproxQFT
import FormalRV.Verifier.ProofGate

/-!
# Circuit-level error bound for approximate QFT gate replacement

This module lifts the approximate-QFT error budget from single rotations to circuits.
`FormalRV.Core.ApproxQFT` proves the per-rotation drop error (`‖e^{iθ}−1‖ ≤ |θ|`) and the arithmetic of
the dropped tail (`∑ m ∈ Ico c n, π/2^m ≤ 2π/2^c`); this module proves that replacing gates inside a
product changes the product by at most the sum of the individual changes (`prod_dist_le`, with
`prod_norm_le_one` and the corollary `prod_dist_le_of_bound`). `rotationMat_sub_one_norm_le` gives the
per-gate drop bound at the matrix level, and `aqft_circuit_error_le` assembles the circuit-level AQFT
error bound `2π/2^c`. The results are stated for arbitrary matrices with `‖·‖ ≤ 1` (which unitaries
satisfy in the L2 operator norm), so they apply to any gate-replacement compiler, not just the AQFT.
-/

namespace FormalRV.Descent.Approx

open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {n : ℕ}

/-- A product of matrices of norm at most one has norm at most one. -/
theorem prod_norm_le_one (hone : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1) :
    ∀ (Us : List (Matrix (Fin n) (Fin n) ℂ)),
    (∀ U ∈ Us, ‖U‖ ≤ 1) → ‖Us.prod‖ ≤ 1 := by
  intro Us
  induction Us with
  | nil => intro _; simpa using hone
  | cons U Us ih =>
      intro h
      have h1 : ‖U‖ ≤ 1 := h U List.mem_cons_self
      have h2 : ‖Us.prod‖ ≤ 1 := ih (fun V hV => h V (List.mem_cons_of_mem _ hV))
      calc ‖(U :: Us).prod‖ = ‖U * Us.prod‖ := by rw [List.prod_cons]
        _ ≤ ‖U‖ * ‖Us.prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
              exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- **THE TELESCOPING BOUND.**  Replacing each factor `Uᵢ` of a product by `Vᵢ` changes the
product by at most `∑ᵢ ‖Uᵢ − Vᵢ‖`, provided every factor has norm at most one.

This is the composition step the AQFT error budget needed and did not have: it turns a
per-rotation bound into a bound on the whole compiled circuit. -/
theorem prod_dist_le (hone : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1) :
    ∀ (Us Vs : List (Matrix (Fin n) (Fin n) ℂ)),
    Us.length = Vs.length →
    (∀ U ∈ Us, ‖U‖ ≤ 1) → (∀ V ∈ Vs, ‖V‖ ≤ 1) →
    ‖Us.prod - Vs.prod‖ ≤ ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum := by
  intro Us
  induction Us with
  | nil =>
      intro Vs hlen _ _
      have : Vs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst this
      simp
  | cons U Us ih =>
      intro Vs hlen hU hV
      cases Vs with
      | nil => simp at hlen
      | cons V Vs =>
          have hlen' : Us.length = Vs.length := by simpa using hlen
          have hU0 : ‖U‖ ≤ 1 := hU U List.mem_cons_self
          have hUs : ∀ W ∈ Us, ‖W‖ ≤ 1 := fun W hW => hU W (List.mem_cons_of_mem _ hW)
          have hVs : ∀ W ∈ Vs, ‖W‖ ≤ 1 := fun W hW => hV W (List.mem_cons_of_mem _ hW)
          have hVprod : ‖Vs.prod‖ ≤ 1 := prod_norm_le_one hone Vs hVs
          -- U * Us.prod − V * Vs.prod = U * (Us.prod − Vs.prod) + (U − V) * Vs.prod
          have key : U * Us.prod - V * Vs.prod
              = U * (Us.prod - Vs.prod) + (U - V) * Vs.prod := by noncomm_ring
          have hstep : ‖(U :: Us).prod - (V :: Vs).prod‖
              ≤ ‖Us.prod - Vs.prod‖ + ‖U - V‖ := by
            rw [List.prod_cons, List.prod_cons, key]
            refine le_trans (norm_add_le _ _) ?_
            refine le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_
            have a1 : ‖U‖ * ‖Us.prod - Vs.prod‖ ≤ ‖Us.prod - Vs.prod‖ := by
              nlinarith [norm_nonneg (Us.prod - Vs.prod), hU0]
            have a2 : ‖U - V‖ * ‖Vs.prod‖ ≤ ‖U - V‖ := by
              nlinarith [norm_nonneg (U - V), hVprod]
            linarith
          have hrec := ih Vs hlen' hUs hVs
          have hzip : (((U :: Us).zip (V :: Vs)).map (fun p => ‖p.1 - p.2‖)).sum
              = ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum + ‖U - V‖ := by
            simp [List.zip_cons_cons, add_comm]
          rw [hzip]
          linarith

/-- **The gate-replacement corollary.**  If `Vs` agrees with `Us` except on a set of positions
where the replacement is by a matrix within `ε` of the original, and there are `k` such
positions, the whole product moves by at most `k · ε`.  (Stated as the general sum bound; the
AQFT instantiation supplies `∑ ≤ 2π/2^c` from `aqft_ladder_error_budget`.) -/
theorem prod_dist_le_of_bound (hone : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1)
    (Us Vs : List (Matrix (Fin n) (Fin n) ℂ)) (B : ℝ)
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, ‖U‖ ≤ 1) (hV : ∀ V ∈ Vs, ‖V‖ ≤ 1)
    (hsum : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum ≤ B) :
    ‖Us.prod - Vs.prod‖ ≤ B :=
  le_trans (prod_dist_le hone Us Vs hlen hU hV) hsum

/-! ## The per-gate drop bound, at the matrix level.

`ApproxQFT.dropRotationError_le` bounds the SCALAR `‖e^{iθ} − 1‖`.  What the telescoping lemma
consumes is the MATRIX norm `‖R_z(θ) − I‖`.  Since `R_z(θ) − I` is diagonal, `l2_opNorm_diagonal`
turns one into the other. -/

open Complex in
/-- A diagonal `2 x 2` difference: `diag(0, z)` has operator norm `‖z‖`. -/
theorem norm_diag_zero_right (z : ℂ) :
    ‖(Matrix.diagonal ![0, z] : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖z‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 ?_
    intro i; fin_cases i <;> simp
  · simpa using norm_le_pi_norm ![(0 : ℂ), z] 1

/-- **THE MATRIX-LEVEL DROP BOUND.**  Replacing a phase rotation by the identity moves the
matrix by at most the angle — the form the telescoping lemma needs. -/
theorem rotationMat_sub_one_norm_le (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M = Matrix.diagonal ![1, Complex.exp ((θ : ℂ) * Complex.I)]) :
    ‖M - 1‖ ≤ |θ| := by
  have hdiff : M - 1 = Matrix.diagonal ![0, Complex.exp ((θ : ℂ) * Complex.I) - 1] := by
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiff, norm_diag_zero_right]
  -- and the scalar bound is the repo's OWN derived per-rotation error: reuse it verbatim
  exact FormalRV.Framework.ApproxQFT.dropRotationError_le θ

/-! ## Claim C, assembled. -/

/-- **CLAIM C — THE CIRCUIT-LEVEL AQFT ERROR BOUND.**

If a compiler replaces, inside a product of norm-at-most-one gates, a set of phase rotations
whose individual drop errors are bounded by the AQFT tail `∑ m ∈ [c, n), π/2^m`, then the
COMPILED product differs from the EXACT product by at most `2π/2^c`.

This is the step that was missing.  `ApproxQFT` proved the per-rotation error
(`dropRotationError_le`) and the arithmetic of the tail (`aqft_ladder_error_budget`); both are
about scalars.  `prod_dist_le` lifts them to the circuit, and `rotationMat_sub_one_norm_le`
supplies the per-gate matrix bound that feeds it. -/
theorem aqft_circuit_error_le {d : ℕ} (c n : ℕ) (hcn : c ≤ n)
    (Us Vs : List (Matrix (Fin d) (Fin d) ℂ))
    (hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1)
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, ‖U‖ ≤ 1) (hV : ∀ V ∈ Vs, ‖V‖ ≤ 1)
    (hdrop : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum
              ≤ ∑ m ∈ Finset.Ico c n, (Real.pi / 2 ^ m)) :
    ‖Us.prod - Vs.prod‖ ≤ 2 * Real.pi / 2 ^ c :=
  le_trans (le_trans (prod_dist_le hone Us Vs hlen hU hV) hdrop)
    (FormalRV.Framework.ApproxQFT.aqft_ladder_error_budget c n hcn)

/-! ## Gates. -/

#verify_clean FormalRV.Descent.Approx.prod_norm_le_one
#verify_clean FormalRV.Descent.Approx.prod_dist_le
#verify_clean FormalRV.Descent.Approx.prod_dist_le_of_bound
#verify_clean FormalRV.Descent.Approx.norm_diag_zero_right
#verify_clean FormalRV.Descent.Approx.rotationMat_sub_one_norm_le
#verify_clean FormalRV.Descent.Approx.aqft_circuit_error_le

end FormalRV.Descent.Approx
