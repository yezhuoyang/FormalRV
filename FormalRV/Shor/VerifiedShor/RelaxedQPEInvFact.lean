/-
  FormalRV.BQAlgo — order finding succeeds with probability at least `4 / (π² · invFact N)`

  `shor_bound_of_peak` (`RelaxedQPE_MMI`) bounds the success of order finding by the textbook
  `κ / (log₂ N)⁴`: it shows the weighted sum is at least `(4/(π² r))·φ(r)` and then bounds Euler's
  totient by `e⁻²/(log₂ N)⁴`.  Here the same sum is bounded with the sharper totient bound of
  `OrderFinding/TotientFactorialBound`, `φ(r)/r ≥ 1/invFact N`, `invFact N` the largest `k` with
  `k! ≤ N`:

  * `shor_sum_ge_totient`: the sum is at least `(4/(π² r))·φ(r)`;
  * `shor_bound_of_peak_invFact`: hence at least `4/(π² · invFact N)`;
  * `Shor_correct_var_relaxed_invFact`: the instance for `probability_of_success`.

  ⚠ REPEATED PROOF STEPS, ON PURPOSE.  The three steps of `shor_sum_ge_totient` are the first three
  steps inside the proof of `shor_bound_of_peak`.  They are repeated here instead of being factored
  out of that proof because `RelaxedQPE_MMI.lean` has 1,820 modules downstream (2026-10-13), and
  editing it makes every one of them rebuild.  When that file is next edited for another reason:
  move `shor_sum_ge_totient` into it, prove `shor_bound_of_peak` from it in two lines, and delete
  this note.
-/

import FormalRV.Shor.VerifiedShor.RelaxedQPE_MMI
import FormalRV.Shor.OrderFinding.TotientFactorialBound

namespace FormalRV.BQAlgo
open FormalRV.Framework
open FormalRV.Framework.Gate

/-- ★ **The assembly up to the totient.**  The weighted sum is at least `(4/(π² r))·φ(r)`: the
`φ(r)` outcomes `s_closest i`, `gcd(i, r) = 1`, are distinct, each has `r_found = 1` and each has
probability at least `4/(π² r)`.  Which lower bound on `φ(r)/r` follows is the caller's choice. -/
theorem shor_sum_ge_totient
    (a r N m n : Nat) (P : Nat → ℝ)
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_peak : ∀ i, i < r → P (FormalRV.SQIRPort.s_closest m i r)
      ≥ 4 / (Real.pi^2 * (r : ℝ))) :
    (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ)
      ≤ ∑ x ∈ Finset.range (2^m), FormalRV.SQIRPort.r_found x m r a N * P x := by
  have h_a_pos : 0 < a := BasicSettingRelaxed_a_pos h_basic_r
  have h_a_lt : a < N := BasicSettingRelaxed_a_lt h_basic_r
  obtain ⟨h_r_pos, h_arN, h_min⟩ := BasicSettingRelaxed_order h_basic_r
  have h_N_pos : 0 < N := BasicSettingRelaxed_N_pos h_basic_r
  have h_r_lt_N : r < N := FormalRV.SQIRPort.Order_r_lt_N a r N h_N_pos
    ⟨h_r_pos, h_arN, h_min⟩
  have h_r_le_N : r ≤ N := Nat.le_of_lt h_r_lt_N
  have h_r_pos_R : (0 : ℝ) < r := by exact_mod_cast h_r_pos
  have h_r_ne_R : (r : ℝ) ≠ 0 := ne_of_gt h_r_pos_R
  set f : Nat → ℝ := fun x => FormalRV.SQIRPort.r_found x m r a N * P x with hf_def
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    refine mul_nonneg ?_ (hP_nonneg x)
    unfold FormalRV.SQIRPort.r_found
    split_ifs <;> norm_num
  have h_step1 :
      ∑ i ∈ Finset.range r, f (FormalRV.SQIRPort.s_closest m i r)
        ≤ ∑ x ∈ Finset.range (2^m), f x := by
    rw [show (∑ i ∈ Finset.range r, f (FormalRV.SQIRPort.s_closest m i r))
          = ∑ x ∈ (Finset.range r).image (fun i => FormalRV.SQIRPort.s_closest m i r), f x
            from ?_]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi ⊢
        exact s_closest_ub_relaxed a r N m n i h_basic_r hi
      · intro x _ _; exact hf_nonneg x
    · rw [Finset.sum_image]
      intros i hi j hj heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact s_closest_injective_relaxed a r N m n h_basic_r i j hi hj heq
  set g : Nat → ℝ := fun i =>
    (if Nat.gcd i r = 1 then (1 : ℝ) else 0) * (4 / (Real.pi^2 * (r : ℝ)))
    with hg_def
  have h_step2 :
      ∀ i ∈ Finset.range r, g i ≤ f (FormalRV.SQIRPort.s_closest m i r) := by
    intro i hi
    rw [Finset.mem_range] at hi
    show g i ≤ f (FormalRV.SQIRPort.s_closest m i r)
    by_cases hcop : Nat.gcd i r = 1
    · show (if Nat.gcd i r = 1 then (1:ℝ) else 0) * (4 / (Real.pi^2 * (r:ℝ)))
            ≤ FormalRV.SQIRPort.r_found (FormalRV.SQIRPort.s_closest m i r) m r a N
                * P (FormalRV.SQIRPort.s_closest m i r)
      rw [if_pos hcop, one_mul]
      have h_rf : FormalRV.SQIRPort.r_found
          (FormalRV.SQIRPort.s_closest m i r) m r a N = 1 :=
        r_found_1_relaxed a r N m n i h_basic_r hi hcop
      rw [h_rf, one_mul]
      exact hP_peak i hi
    · show (if Nat.gcd i r = 1 then (1:ℝ) else 0) * (4 / (Real.pi^2 * (r:ℝ)))
            ≤ f (FormalRV.SQIRPort.s_closest m i r)
      rw [if_neg hcop, zero_mul]
      exact hf_nonneg _
  have h_step3 :
      ∑ i ∈ Finset.range r, g i
        = (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ) := by
    show (∑ i ∈ Finset.range r,
           (if Nat.gcd i r = 1 then (1:ℝ) else 0) * (4 / (Real.pi^2 * (r:ℝ))))
          = (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ)
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    rw [Nat.totient]
    push_cast
    rw [show ((Finset.range r).filter (Nat.Coprime r)).card
          = ((Finset.range r).filter (fun i => Nat.gcd i r = 1)).card from ?_]
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
          Nat.smul_one_eq_cast, Finset.filter_congr_decidable]
    · congr 1; ext i; simp [Nat.Coprime, Nat.coprime_comm]
  calc (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ)
      = ∑ i ∈ Finset.range r, g i := h_step3.symm
    _ ≤ ∑ i ∈ Finset.range r, f (FormalRV.SQIRPort.s_closest m i r) :=
          Finset.sum_le_sum h_step2
    _ ≤ ∑ x ∈ Finset.range (2^m), f x := h_step1

/-- ★★ **The sharper form**: `shor_sum_ge_totient` with Euler's totient bounded by `1/invFact N`,
`invFact N` the largest `k` with `k! ≤ N` (`totient_div_ge_inv_invFact`).  At a 2048-bit `N` this
is `4/(300 π²) ≈ 1.35·10⁻³` where the textbook form gives `3.1·10⁻¹⁵`. -/
theorem shor_bound_of_peak_invFact
    (a r N m n : Nat) (P : Nat → ℝ)
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_peak : ∀ i, i < r → P (FormalRV.SQIRPort.s_closest m i r)
      ≥ 4 / (Real.pi^2 * (r : ℝ))) :
    (∑ x ∈ Finset.range (2^m), FormalRV.SQIRPort.r_found x m r a N * P x)
      ≥ 4 / (Real.pi^2 * (FormalRV.SQIRPort.invFact N : ℝ)) := by
  obtain ⟨h_r_pos, h_arN, h_min⟩ := BasicSettingRelaxed_order h_basic_r
  have h_N_pos : 0 < N := BasicSettingRelaxed_N_pos h_basic_r
  have h_r_lt_N : r < N := FormalRV.SQIRPort.Order_r_lt_N a r N h_N_pos
    ⟨h_r_pos, h_arN, h_min⟩
  have h_r_pos_R : (0 : ℝ) < r := by exact_mod_cast h_r_pos
  have h_r_ne_R : (r : ℝ) ≠ 0 := ne_of_gt h_r_pos_R
  have h_phi : (1 : ℝ) / (FormalRV.SQIRPort.invFact N : ℝ)
      ≤ (Nat.totient r : ℝ) / (r : ℝ) :=
    FormalRV.SQIRPort.totient_div_ge_inv_invFact r N h_r_pos (Nat.le_of_lt h_r_lt_N)
  have h_rewrite :
      (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ)
        = (4 / Real.pi^2) * ((Nat.totient r : ℝ) / (r : ℝ)) := by
    field_simp
  have h_target : 4 / (Real.pi^2 * (FormalRV.SQIRPort.invFact N : ℝ))
      = (4 / Real.pi^2) * (1 / (FormalRV.SQIRPort.invFact N : ℝ)) := by
    rw [mul_one_div, div_div]
  have h_step4 : 4 / (Real.pi^2 * (FormalRV.SQIRPort.invFact N : ℝ))
      ≤ (4 / (Real.pi^2 * (r : ℝ))) * (Nat.totient r : ℝ) := by
    rw [h_rewrite, h_target]
    exact mul_le_mul_of_nonneg_left h_phi (by positivity)
  exact le_trans h_step4 (shor_sum_ge_totient a r N m n P h_basic_r hP_nonneg hP_peak)

/-- ★ The same instance of `shor_bound_of_peak_invFact`: order finding succeeds with probability
at least `4/(π² · invFact N)`. -/
theorem Shor_correct_var_relaxed_invFact
    (a r N m n anc : Nat) (u : Nat → FormalRV.SQIRPort.BaseUCom (n + anc))
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (h_modmul : FormalRV.SQIRPort.ModMulImpl a N n anc u)
    (h_wt : ∀ i, i < m → FormalRV.SQIRPort.uc_well_typed (u i)) :
    FormalRV.SQIRPort.probability_of_success a r N m n anc u
      ≥ 4 / (Real.pi^2 * (FormalRV.SQIRPort.invFact N : ℝ)) :=
  shor_bound_of_peak_invFact a r N m n
    (fun x => FormalRV.SQIRPort.prob_partial_meas
      (FormalRV.Framework.basis_vector (2 ^ m) x)
      (FormalRV.SQIRPort.Shor_final_state m n anc u))
    h_basic_r
    (fun _ => FormalRV.SQIRPort.prob_partial_meas_nonneg _ _)
    (fun i hi => QPE_MMI_correct_relaxed a r N m n anc i u h_basic_r h_modmul h_wt hi)

end FormalRV.BQAlgo
